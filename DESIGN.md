# provenfix — temporal-contract analysis and repair for Clojure

Status: design draft, no code. Sources: Song et al., *ProveNFix: Temporal Property-Guided Program Repair*, FSE 2024 (doi 10.1145/3643737, plus its appendix with the 17 primitive specs and the LTL→IntRE table); Song, Foo, Chin, *Specifying and Verifying Future Conditions*, SAS 2025 (the follow-up that replaces per-call future checks with obligations carried in the state). Reference implementation: `songyahui/infer_TempFix` (OCaml, on Infer, C only).

## 0. Frame

**Classification.** Large scope, high uncertainty. The paper defines a core imperative language with no exceptions, closures, laziness or dynamic dispatch, while idiomatic Clojure is built almost entirely from those. The engine (IntRE plus derivative-based inclusion) transfers directly. The frontend, the semantics of Clojure constructs, and the repair templates are new work, so the full protocol applies.

**Top-level component map** (confirm before decomposition):

| # | Component | Responsibility |
|---|-----------|----------------|
| 1 | Spec language | EDN: a lifecycle shorthand compiled to IntRE triplets (pre / post / future), validated with Malli |
| 2 | IntRE kernel | Trace and pure formulae, LTL sugar, normalisation, derivatives, inclusion TRS with counterexamples |
| 3 | Pure solver | Path constraints over nil/truthiness/equality/integer intervals; Z3 behind a protocol for later |
| 4 | Frontend | Clojure source → core IR with source spans (see §7 for the frontend decision) |
| 5 | Analyzer | Forward rules over the IR, obligation-carrying state, spec inference, bottom-up over call-graph SCCs, summary cache |
| 6 | Repair | Fault localisation, deductive synthesis from the spec pool, Clojure templates, rewrite-clj patches, re-verification |
| 7 | Reporting | Findings with witness paths, stable finding identity, human/JSON/SARIF/clj-kondo output |
| 8 | Surfaces | CLI (`check`, `infer`, `fix`, `diff`), CI/agent gate, LSP diagnostics plus code actions |

**Assumptions** (each one is material and open to correction):

1. The tool runs on the JVM as a Clojure deps.edn project, because every precise frontend option needs either the JVM or tools.analyzer. Babashka is out of scope for the analyzer itself.
2. The target is application code using a small set of effectful APIs (JDBC/next.jdbc, message brokers, locks, HTTP clients, S3 multipart). It is not arbitrary metaprogramming-heavy code. Unsoundness is accepted and documented; the goal is precision on idiomatic code, not a proof of absence.
3. Default mode is bug-finding, as in FSE'24. All feasible branches count, including branches on opaque guards, because a leak on one arm of `(if (valid? x) ...)` is the typical real bug. The mode filter suppresses only two classes of finding: violations that would follow from *assumed* aliasing between values whose identity is undecided (these become inferred preconditions instead, §5), and precondition failures about values from code the analysis cannot see (results of unknown functions, which may already be open). Throw completions introduced by the may-throw policy (§4) are first-class paths and are not subject to this filter, since otherwise scenario A.2, the most common real bug, would only appear under `--verify`. A `--verify` mode, as in SAS'25, reports every over-approximated violation. Both share the engine and differ only in the reporting filter.
4. Primitive specs are written by hand per API family (on the order of 10–30 per codebase), as in the paper's 17. Mining specs from library source, the paper's §7.5, is a later extension.
5. Patches are proposals. Nothing is written into a target repository without an explicit `fix --apply`.

**Acceptance criteria**

| ID | Criterion | Verification |
|----|-----------|--------------|
| AC1 | Inclusion checker is correct on the full event algebra (`_`, `!A(v)`, `!_(v)`, conjunctions) and under unknown value identity | test.check property: TRS verdict equals brute-force bounded enumeration over a finite concrete alphabet (labels × values in the formulae + one fresh value), enumerated for every aliasing partition of the symbolic values consistent with the path constraint; ≥10k cases, including counterexample validity |
| AC2 | The paper's worked examples, translated to Clojure, give the paper's verdicts and inferred futures | `test/corpus/paper/` covering Fig. 2 (four wrappers, including inferred futures), Fig. 3 (aliasing double release), Fig. 4 (obligation pushed to caller, no false positive), Fig. 5/7 (unchecked return); expected results as EDN snapshots |
| AC3 | Use case A is detected on every listed scenario (§2.A) with no false positives on the correct variants, in the default bug-finding mode | `test/corpus/lifecycle/` with paired buggy/correct files; CI asserts exact finding sets in default mode and a superset under `--verify` |
| AC4 | Inferred contracts propagate across ≥3 levels of wrappers and reach the right call site | corpus test: a leak introduced at depth 3 is reported at the caller that drops the handle, not at the primitive |
| AC5 | Every emitted patch removes the targeted violation, introduces none, and compiles | the repair loop re-analyses each candidate; a test asserts that patched corpus files are clean and load with `clojure -M -e (require ...)` |
| AC6 | `provenfix diff base head` reports only new violations and changed inferred contracts, with identity that survives line shifts | git fixture repo with a reformatting-only commit (expect zero findings) and a commit that drops a rollback (expect one) |
| AC7 | LSP publishes diagnostics for an edited buffer and offers the repair as a code action | lsp4clj test client end to end, plus a manual Helix session |
| AC8 | Useful on real code | run on 3–5 open-source Clojure projects that use next.jdbc or similar resources; triage findings by hand; report precision. Running on private repositories is ask-first |

**Boundaries.** *Always:* create and modify `~/projects/provenfix`, download open-source corpora into scratch, run tests. *Ask first:* creating the Forgejo repo and pushing; running against private or company repositories; installing the B gate as an agent hook (through `agentctl`/`agents.edn`, never by hand-editing generated config); the frontend choice in §7. *Never:* apply patches to a target repository without `--apply`; send target source to external services.

## 1. What is taken from the papers, and what changes

FSE'24 contributes three ideas worth keeping intact. The first is the **triplet spec** with a future-condition: a callee states what the *rest of the program* must do with its result, for example `ret≠nil → F close(ret)`. The second is **specification inference from a handful of primitives**: a procedure's spec is the strongest summary of its body, and any obligation that cannot be discharged locally but refers only to parameters or the return value becomes that procedure's own pre- or future-condition. This frame inference is what makes the analysis compositional and is why Fig. 4's Infer false positive disappears: the socket obligation is pushed to callers instead of being reported. The third is **proof-guided repair**: a failed inclusion is localised by matching the actual and expected traces from the end (the "sandwich" in §6.1), and the missing behaviour is synthesised as calls drawn from the spec pool.

SAS'25 changes the mechanics in a way that suits Clojure better. Instead of re-checking each callee's future against the whole remainder of the body (quadratic, with repeated sub-proofs), the analysis state is a disjunction of `(π ; θ ; F)` where `F` is a conjunction of pending obligations. Each event the program emits is *subtracted* from every pending obligation by taking a derivative. A ⊥ result is an immediate violation at that event, such as a use after close. A non-nullable obligation left at function exit is either a leak, if it mentions only locals, or part of the inferred future, if it mentions `ret` or parameters. This makes the analysis a single forward pass and produces violation locations as a side effect. We adopt the SAS'25 state model for checking and keep the FSE'24 machinery (full inclusion, constraint propagation, synthesis) for preconditions, spec comparison and repair.

Two details of FSE'24 should not be transcribed literally. Its derivative step tests `I ⊆ J` between single events, but with `_`, `!A(v)`, `!_(v)` and conjunctions the events overlap. Taking derivatives only over the antecedent's `fst` events gives false failures. `_·a ⊑ (!close(x)·a) ∨ (close(x)·a)` holds, because the consequent is semantically `_·a`, but `_ ⊆ J` fails for both `J`, both branches derive to ⊥, and a violation is reported. The kernel must therefore split the alphabet at each unfold step into disjoint minterms, the satisfiable conjunctions of the event predicates occurring on both sides, as symbolic automata do. Definition 5 also quantifies ∀ over consequent disjuncts and ∃ over antecedent disjuncts, which serves the repair search ("which expected case has no witness") but is not language inclusion. The kernel defines ⊑ semantically and exposes the per-disjunct witness search separately for repair. AC1's brute-force oracle settles both points empirically.

## 2. Use cases

### A. Lifecycle contracts

This is the core engine use case; B and C are delivery surfaces for it. The user-level form is a lifecycle declaration such as `begin-transaction!` → exactly one of `commit!`/`rollback!`, with no use after the end. The same pattern covers ack/nack of broker messages, lock/unlock, JDBC connection and statement close, HTTP response-body close, and multipart upload complete/abort. The scenarios that become the corpus:

1. Transaction leaked on a normal path: an `if` branch returns before commit.
2. Transaction leaked on the exceptional path: `execute!` throws between begin and commit with no `try`. This is the most common real bug, and the paper's language cannot express it because it has no `throw`; §4 adds exceptional completion.
3. Double end: commit followed by rollback in a `catch` that also covers the commit itself.
4. Use after end: `execute!` after `commit!`.
5. Correct variants: `try`/`catch` rollback-and-rethrow, `try`/`finally`, and a helper that takes the transaction as a parameter. The helper's inferred precondition "tx open" is satisfied by callers and violated by one deliberate bad caller.
6. Lifecycle behind a macro: `with-open` expands to `try`/`finally .close`, which the analysis must see through. `next.jdbc/with-transaction` expands to a call that invokes a closure, so its spec is a *bracket*: `transact` invokes arg 1 once with a fresh open handle and closes it afterwards.
7. A Clojure-specific bug the paper cannot express: a lazy seq built inside `with-open` or `with-transaction` that uses the handle and escapes the scope, so the use runs after the close. This needs deferred-trace values (§4) and is scheduled after the core.
8. Unchecked return, the paper's URV class: a function returns `nil` or `{:error ..}` on failure and the result is used without a check. The spec form is `ret=nil ∧ G !_(ret)`.

### B. Gate for agent-produced patches

An agent's patch is checked independently of its tests and its explanation. `provenfix diff --base REV [--head REV]` analyses both revisions, each in its own JVM because analysis loads the target namespaces: the base in a temporary `git worktree`, the head in another worktree or the working tree. Both sides use the same relative paths and the same absolute spec files, and their raw EDN results are compared in the parent. Summary caching is not used by `diff`: JVM start-up and namespace loading dominate (next.jdbc: about 0.2 s of analysis in a 2.5 s run). The command reports three classes of finding.

- **New violations:** present at head, absent at base. These fail the gate with a non-zero exit code and a witness path listing the source locations of the offending event sequence.
- **Fixed violations:** reported as information only.
- **Contract drift:** a function's inferred triplet changed even though nothing is violated. A wrapper that used to close a connection and now returns it open has acquired an obligation for every caller. That is an API change a reviewer should see, and the gate can be configured to block it on public vars.

Finding identity must survive line shifts, so it is keyed on `(var, rule, kind, path kind, event label, origin callee)` and compared as a multiset, not on line numbers. Base-side findings act as the baseline for `diff`, and for `check` a committed `.provenfix/baseline.edn` (written by `check --write-baseline`) suppresses one occurrence of each accepted finding. A file whose namespace fails to load is reported as an error rather than silently skipped: `check` exits 2, and `diff` excludes that file from the comparison, lists it, and exits 1, because missing findings there are not evidence of a fix. The gate also refuses to read a partial head analysis as a fix. A var whose head analysis lost paths (path cap), its whole summary (work budget) or forms (analyser errors) that the base did not lose, or that lost them on both sides but reports different findings, is excluded from the comparison and listed as not compared. The per-arity budget is counted in evaluation steps (`PROVENFIX_FN_BUDGET_STEPS`, default 10⁶, about 20 s on a laptop), not time, so loss and therefore the gate's verdict do not depend on machine load; a wall-clock backstop (`PROVENFIX_FN_BUDGET_MS`, default 10 min) only guards against a single step that never returns, and its warning says it is machine-dependent. A patch must not edit its own judge either: when a spec file inside the repository differs between base and head, `diff` reports it and fails unless `--allow-spec-changes` is given. Drift compares contracts with parameters renamed to their positions, so renaming a parameter is not drift. Exit codes are 0 for clean, 1 for new findings, analysis loss, spec edits, or gating drift with `--fail-on-drift` (public vars only), and 2 for tool or load errors. Known gap: finding identity ignores `:assumed`, so under `--verify` a definite violation that becomes a latent one is not visible to `diff`. The same loop serves the tool's own repairs (§6), so agent patches and machine patches go through one checker. Integration points are a CLI exit code for CI, SARIF for forge annotations, and a Claude Code PostToolUse/Stop hook provisioned through `agentctl`, which is ask-first.

### C. Editor feedback

The user's PoC shape (contracts in EDN, AST plus LSP data, inferred wrapper obligations, violations shown in the editor) is the whole system scoped to an editor. clojure-lsp has a documented custom-linter API (`:linters {:custom {my.ns/lint {...}}}`, with `clojure-lsp.custom-linters-api`, a `db` of analysis data and `reg-diagnostic!`), verified in clojure-lsp's settings docs. The documented surface is diagnostics only: no code-action hook is described, though that is not confirmed against the API namespace. It runs inside clojure-lsp's own process, very likely SCI-interpreted in the native binary, which is also unconfirmed. The plan is therefore a standalone diagnostics-and-code-actions LSP server (`provenfix lsp`), which editors such as Helix run alongside clojure-lsp, with an optional thin custom-linter shim that queries the provenfix daemon for users who want everything in clojure-lsp's list. As built (M5), the server frames the LSP base protocol itself on jsonista instead of using lsp4clj: lsp4clj 2.x sits on jsonrpc4clj (core.async, promesa, cheshire, camel-snake-kebab, Clojure 1.11), and the server must run inside the target project's classpath, where those would collide with the project's own pins (next.jdbc pins Clojure 1.10.3). Messages are handled serially. Every buffer change is re-analysed as text without evaluation, and a save reloads the namespace. Diagnostics carry the witness path as related information. A code action is offered only for a repair that `repair/verify` accepts, and it is sent as one minimal TextEdit. stdout is reserved for the protocol, and output printed while loading user code goes to stderr. AC7 is covered over the real framing, in process and through a `bin/provenfix lsp` subprocess, and was checked in Helix 25.07: the diagnostic appears, the catch-rethrow quick fix applies, and the marker clears. The clojure-lsp custom-linter shim is deferred. Incrementality comes from the summary cache: an edit invalidates the edited var's SCC and its callers only when the var's inferred triplet changed, which is the same notion as B's contract drift.

## 3. Specification language

Two layers. The core layer is IntRE written as EDN, kept close to the paper so its specs translate one to one:

```clojure
;; events:  [:ev label v] [:ev label :_]  [:not label v]  [:not-any v]  :any  [:and e1 e2]
;; traces:  :eps :bot e [:cat t ...] [:alt t ...] [:star t]
;; sugar:   [:F t] [:G e] [:U e1 e2] [:X t] [:once t]  ; future (LTL → IntRE per TR App. A)
;;          [:P t] [:S e1 e2]                         ; past, for preconditions
;; pure:    true [:nil? v] [:some? v] [:truthy v] [:= v c] [:= v w] [:< v c] [:and ..] [:or ..] [:not ..]
;;          (v, w: symbolic values or access paths; c: constants)
;; Φ:       [[pure trace] ...]                        ; disjunction of cases
{:specs
 {java.io.InputStream/.close {:post [[true [:ev :io/close this]]]
                              :future [[true [:G [:not-any this]]]]}}}
```

The user-facing layer is the lifecycle shorthand, which compiles to core triplets and covers use case A without writing regular expressions:

```clojure
{:lifecycles
 {:pg/tx
  {:open    {app.db/begin-transaction! {:handle :ret :fails-when [:nil? :ret]}}
   :close   {app.db/commit!   {:handle 0}
             app.db/rollback! {:handle 0}}
   :use     {app.db/execute!  {:handle 0 :throws true}}
   :on-throw :must-close}}          ; exceptional exits carry the same obligation

 :brackets
 {next.jdbc/transact {:invokes 1 :times :once :handle :fresh :lifecycle :pg/tx}}

 :escapes                          ; Fig. 13 "consume": treat as discharged, not leaked
 {clojure.core/swap! #{1} clojure.core/reset! #{1} com.stuartsierra.component/start #{0}}

 :throws {:default :unknown-and-interop        ; policy, see §4
          :never   [clojure.core/assoc clojure.core/get clojure.core/str]}}
```

`begin-transaction!` compiles to `post: (some? ret ∧ open(ret)) ∨ (nil? ret ∧ ε)` and `future: (some? ret ∧ F close(ret)) ∨ (nil? ret ∧ G !_(ret))`. `commit!` compiles to `pre: P(open(h) · (!close(h))★)`, `post: close(h)`, `future: G !_(h)`. `execute!` gets the same precondition and emits `use(h)`. The paper's 17 C primitives map onto this directly, which is how the paper corpus (AC2) is expressed. Specs can be supplied from the project (`.provenfix/specs.edn`), from library jars (`META-INF/provenfix/*.edn`, like clj-kondo exports), and as `^:provenfix/spec` metadata on vars.

## 4. Clojure semantics in the core IR

The IR is the paper's Fig. 9 language extended with what Clojure requires: `let` (single assignment, which gives SSA for free and removes most of the paper's aliasing problems), `if`, `do`, `invoke` (var, local, keyword, interop instance/static, protocol method, multimethod), `fn` (closure with captured locals), `loop`/`recur`, `throw`, `try`/`catch`/`finally`, `case`, and the value forms needed for tracking: constants, locals, collection literals and access paths (`(:conn ctx)` becomes the path `ctx.:conn`, the analogue of the paper's `p->f`). Every node carries a source span for reporting and for patch placement.

The construct-level decisions are as follows.

- **Values.** Symbolic values are parameters, `ret`, fresh results of opaque calls, and access paths over these. Events carry symbolic values, and event-predicate matching is decided by value identity, which immutability makes exact for locals. Values obtained through mutable cells (atoms, volatiles, Java fields) are fresh on each read.
- **Completion kinds.** Clojure has no early `return`, so the paper's completion codes reduce to *normal* and *throw*. A state disjunct carries `k ∈ {normal, throw}`. `try`/`finally` appends the finally trace to both kinds; `catch` converts throw to normal when its class can match; an uncaught throw disjunct propagates to the function's exceptional summary. Futures and obligations are split by completion kind through a pure literal `thrown`, so a spec can require rollback on both exits (`:on-throw :must-close`) or only on normal exit.
- **Which calls throw.** This is policy, not inference. The default is that spec'd calls marked `:throws`, Java interop, and calls with no spec and no analysable source may throw, while an allowlist of pure `clojure.core` functions never throws. A strict mode treats every call as throwing. Without this policy, scenario A.2 is invisible; with an overly broad policy, every function that opens a resource without `try` becomes a finding. The allowlist is the precision knob.
- **Higher-order code.** A closure passed to a callee with an `:invokes` spec is analysed inline at the call, once or starred for `:many`. Bracket specs add the open/close events around it. A closure passed anywhere else, or stored, makes its captured handles *escape*. Escape follows the paper's Fig. 13: a `consume(v)` event that discharges every obligation on `v`, trading false negatives for fewer false positives, and is reported at `--verify` level only.
- **Escape sinks.** Atoms, maps placed into component systems, channels, and unknown functions are configurable as escapes (`:escapes`). Passing a handle to a function whose source is analysable is not an escape: that function's inferred spec decides.
- **Dynamic dispatch.** *(M6.)* Protocol methods and multimethods resolve to the union of the triplets of the implementations visible on the classpath. Each implementation is an extension point, so the union is a disjunction, not a join, and an unknown dispatch target falls back to the escape policy. Implementations come from `defmethod`, `extend`/`extend-protocol`/`extend-type` and inline `deftype`/`defrecord` methods; each becomes a synthetic var (`ns/mm$<dispatch>`, `ns/method$Type`). The union is pruned by a keyword dispatch value known from π (`:default` excludes the other constant values) and by the argument's known class (record constructors, map literals, a callee's `:ret-class`).
- **Loops and recursion.** `loop`/`recur` uses the paper's single unfold by default. Self- and mutual recursion is analysed per SCC to a fixpoint on inferred triplets, with a widening step that generalises repeated obligation shapes into a star after N iterations. Per-element obligations use *bag predicates* (M6): a collection `c` has one representative element `[:get c :provenfix/elem]` and an emptiness flag `[:get c :provenfix/empty]`. A traversing HOF passes the element to its callback and, by `:collect`, makes the callback result (or the input element) the result's element; `seq`/`first`/`next`/`chunk-first` carry the element through `doseq`; `count` and `seq` tie emptiness to their results. A traversal that runs zero times does so only over an empty collection, so `(mapv io/reader fs)` followed by `(run! #(.close %) rs)` or `doseq` is clean, while `count`-ing the readers leaks. Caveat: one representative stands for every element, so `(.close (first rs))` discharges the obligation for all of them (a known false negative, fixture `corpus.bags/first-reader-closed`); filters (`:collect :input`) do not correlate emptiness.
- **Laziness.** `map`/`filter`/`for` and similar functions over a closure produce a *deferred-trace* value: the closure's events are attached to the value and emitted wherever it is realised or escapes. Realisation by `doall`/`vec`/`reduce` inside the scope emits them in place; escape from a bracket emits them after the bracket's close event, which is how scenario A.7 surfaces as a use-after-close. *(M6.)* A summary marked `:lazy` (`line-seq`; `map`, `filter`, `keep`, `remove`, `mapcat`; `clojure.lang.LazySeq/new`, which `lazy-seq` and `for` expand to) runs in capture mode and attaches its events, and those of lazy arguments, to its result. Any other call realises its arguments' events at the call site, except inline closures that only pass the value through. At function exit, deferred events over parameters or `ret` go into the summary case as `:deferred` (callers realise them; `diff` reports a new one as contract drift); events over locals are realised at exit, after any `with-open` close. A lazy value stored in an atom or never realised loses its events (false negative).
- **Macros.** Handled entirely by the frontend. With macroexpansion, `with-open`, `when-let`, `->` and `doto` need no special code; without it, they need models (§7).

## 5. Engine

The state is a set of disjuncts `(π ; θ ; F ; k)`: path constraint, emitted trace, pending obligations (a conjunction of IntRE formulae, each tagged with the event and source location that created it), and completion kind. A call `r = f(y*)` looks up or infers `f`'s triplet and, for each state disjunct and callee case, does three things. It checks `θ ⊑ pre[y*/x*]` with the inclusion TRS; failure with a precondition mentioning only parameters is a *frame* that becomes the current function's inferred precondition, while any other failure is a violation. It subtracts the callee's post-trace events from every pending obligation, where ⊥ is a violation at this call. It conjoins the instantiated future-condition to `F`. At function exit, each pending obligation is classified by whether it is nullable (discharged) and by the values it mentions: only `ret` or parameters means it becomes the inferred future, while a local that did not escape means a leak at the exit point of that path.

The inclusion TRS implements Antimirov partial derivatives with minterm splitting (§1) and memoised hypotheses for termination, as in FSE'24 Fig. 12. It produces a counterexample trace on failure, which reporting and repair both consume. Event matching depends on value identity, and identity is not always known. Two parameters may be the same transaction, and an access path such as `ctx.:conn` may equal a local, as in FSE'24 Fig. 3 (`q = p->f`). The pure fragment therefore includes equalities and disequalities between symbolic values and access paths, maintained with union-find with congruence over paths. Values created inside the body (results of calls, `%n`) are distinct from every other non-constant term unless an equality says otherwise; parameters and paths have undecided identity. Undecided identity is assumed distinct, but when subtracting an event such as `use(b)` from an obligation such as `G !_(a)` the analysis also evaluates the identified case. If identifying `a` and `b` would produce a violation, the function gets an inferred precondition `{:alias-eq a=b :req ⊥}` instead of a finding, so `(defn f [a b] (commit! a) (execute! b))` is clean and a caller passing the same transaction twice is reported at the call. Callers decide such conditions with the same identity rule, so two separately opened transactions never trigger it. Under `--verify` the identified case is also reported as a latent finding. The pure solver decides conjunctions of these literals and of literals over nil/truthiness/equality to constants/integer bounds, which covers the guards Clojure code actually writes (`if`, `when-let`, `some?`, `nil?`, `=`, `pos?`, keyword checks such as `(:error r)`). Guards it cannot interpret introduce a fresh boolean, so both branches stay feasible; in bug-finding mode, a violation whose path constraint mentions such a boolean is suppressed.

Inference runs bottom-up over the call graph's SCCs. Summaries are cached by a hash of the var's lowered IR (with source positions), the spec fingerprint, the mode, and its callees' summaries, persisted in `.provenfix/cache.edn` for non-recursive SCCs (M4). Two normalisations make the cache key and `diff` stable across JVMs: macro and compiler gensyms in the IR (`p__13186`, `loop_4521`) are renamed to ordinals in creation order, and the order-free parts of a summary (cases, π literals, preconditions, futures) are sorted, because exploration order depends on fresh-value numbering, which shifts when callee summaries come from the cache.

Findings depend on analysis scope. A function whose source is outside the analysed paths and which has no spec is an unknown call, and its results are opaque; the bug-finding filter then suppresses precondition failures about them. Analysing `lifecycle.clj` alone therefore loses the `helper-without-begin` finding that the full corpus run reports, because `make-handle` becomes opaque. `diff` must analyse the identical path set on both revisions, or scope differences appear as fixed or new findings.

## 6. Repair

Repair follows FSE'24 and adds re-verification, which the paper leaves as future work. For each violation, the counterexample and expected trace go through the reverse-matching localisation to find the smallest segment whose behaviour fails to entail its required spec, plus the target spec `π ∧ θ_target` for that segment. Synthesis searches the spec pool (primitives plus inferred specs) for a call sequence whose posts subtract `θ_target` down to ε, with arguments chosen from in-scope values of matching role. Calls alone produce correct but un-idiomatic Clojure, so the synthesised call sequence is then placed by a template chosen from the violation kind:

| Violation | Template |
|-----------|----------|
| missing release on a normal path | insert the call into the `do`/`let` body before the path's tail, preserving the tail value (`(let [r tail] (release! h) r)`) |
| missing release on the exceptional path | wrap the acquire's scope in `try`/`catch Throwable` with release-and-rethrow, or `try`/`finally` when the release is required on both kinds |
| `Closeable` acquire with release on every path | rewrite to `with-open` |
| conditional acquire (nil on failure) | guard the release with `when` / `when-some` (the paper's conditional patch) |
| double release / use after release | delete the later event's call (the paper's deletion), or move the use before the release when the move is data-independent |
| unchecked return | bind a temporary and guard with the handler named in the spec (`:on-failure`), the paper's Fig. 7 |

Patches are produced with rewrite-clj, so formatting and comments survive. Every candidate is re-analysed, and only candidates that remove the targeted violation and introduce none are offered, ranked by edit size.

## 7. Approaches

The engine and the frontend are independent choices and are compared separately.

**Engine.** (E1) A literal FSE'24 port: per-call future checks against the remainder of the body, under-approximating, with bounded unrolling. It meets AC2 and AC3, but checking is quadratic in body length and violation locations need a separate pass; reversing the choice later means rewriting the analyzer core. (E2) The SAS'25 obligation-carrying state for checking, plus the FSE'24 TRS for preconditions, spec comparison and repair (recommended). It meets every criterion with one forward pass, and the same state supports both reporting modes. Its cost is the minterm-correct derivative implementation, which E1 needs anyway. (E3) Compile lifecycles to per-resource typestate automata and run a dataflow analysis over a CFG, as Infer's Topl does. This is the simplest to build and fast, but it loses the trace algebra that inference over arbitrary futures, contract drift (B) and synthesis targets (repair) depend on. It satisfies AC3 but not AC4–AC6 without reinventing E2. E2 is the simplest approach that satisfies all criteria.

**Frontend.** (F1) tools.analyzer.jvm on the project classpath gives fully macroexpanded ASTs, resolved vars, and inferred Java classes for interop. Every macro, including `with-transaction` and in-house macros, is handled correctly without models. The cost is that it *loads the target namespaces*: in B this executes agent-written code at analysis time, in C it means a slow, side-effectful startup on a large monorepo, and analysis fails on any namespace that does not load. (F2) A static frontend: the edamame reader with locations, clj-kondo analysis for var and alias resolution, and built-in expansion models for clojure.core's control macros, with project macros either modelled in EDN or expanded through clj-kondo-style hooks. It runs no target code and starts fast, which fits C and makes B safe. It is blind to unmodelled macros, treating them as opaque calls whose arguments run in sequence, and to interop types without hints. (F3) Both frontends behind the IR boundary: F1 for CLI and CI, where the code is about to be loaded by tests anyway, and F2 for the LSP. This has the highest cost, and the two frontends will disagree on edge cases, which then needs differential tests.

The recommendation is to build F1 first. It is the fastest route to the precise reference behaviour that AC2–AC5 are measured against, and the IR boundary keeps F2 an additive change. Whether F1 is acceptable for B and C depends on one fact that cannot be derived from here, which is the question below.

## 8. Milestones

| M | Content | Exit criterion |
|---|---------|----------------|
| M0 | IntRE kernel, minterm derivatives, inclusion TRS, pure solver, EDN spec parser and lifecycle compiler | AC1 green |
| M1 | IR, forward rules with obligation state, completion kinds, F1 frontend, `check` CLI | AC2 green on intraprocedural examples |
| M2 | Spec inference, SCC fixpoint, escapes, brackets, throw policy, alias preconditions, `--verify` | AC2 fully, AC3, AC4 |
| M3 | Repair: localisation, synthesis, templates, rewrite-clj, re-verification, `fix` | AC5 |
| M4 | `diff`, finding identity, baseline, SARIF, contract drift, persistent summary cache; agent hook (ask-first) | AC6 |
| M5 | LSP server with diagnostics and code actions; optional clojure-lsp shim; F2 if required | AC7 |
| M6 | Real-world evaluation, deferred traces for laziness (A.7), bag predicates, protocol/multimethod dispatch unions | AC8 |

## 8a. M6 results (2026-10-22, commit 6c3e092)

Shipped specs only (`libs.edn`, one `:java/closeable` lifecycle), `--no-cache`, mode `bugs`. Findings were triaged by hand: *true* means the handle really is not closed on that path; *low* means the true leak only holds memory or native buffers until GC (in-memory or gzip streams).

| corpus | files | fns | findings | true (of which low) | FP | precision |
|---|---|---|---|---|---|---|
| next.jdbc 9ca4e70 | 18 | 271 | 0 | – | – | – |
| usermanager-example d85f20d | 3 | 36 | 0 | – | – | – |
| babashka/fs 97f1a6c | 1 | 175 | 1 | 1 (1) | 0 | 1/1 |
| clj-http fe257f7 | 9 | 266 | 7 | 4 (4) | 3 | 4/7 |
| migratus 8c7fa94 | 9 | 226 | 2 | 0 | 2 | 0/2 |
| aws-api b4162ea | 33 | 324 | 4 | 0 | 4 | 0/4 |
| **open source total** | 73 | 1298 | 14 | 5 (5) | 9 | 36 % |
| private monorepo (35 projects) | 1084 | 10804 | 36 | 35 (17) | 1 | 97 % |

Open-source false positives by cause:
- an in-memory stream stored in a structure the analysis cannot follow (aws-api ×4: a map whose key and value are both computed; `merge` over a `reduce-kv`; the exceptional path of an `io/reader` over a byte array);
- a response body that reaches the caller through several map transformations (clj-http ×2);
- a wrapper whose `.read` probe may throw, where the caller arguably owns the stream (clj-http ×1);
- a close that depends on a configuration flag (migratus ×2).

The private true positives include non-pooled JDBC connections opened on every call, and a read-only connection left idle in a transaction for a whole daily job. The remainder are reader/stream leaks on normal and exceptional paths, and protocol extensions that hand a fresh stream to `setBinaryStream`, which the dispatch union found.

Identities, not just counts, were checked against the earlier hand triage: every triaged private finding reappears with the same function and path kind. Recall evidence:
- a grep of the largest private service (1206 fns) found no open outside `with-open`, and the analysis found 0;
- the A.7, bag and dispatch fixtures are mutation-checked: removing any one mechanism fails at least one fixture.

Engine fixes driven by the open-source run, each with a corpus fixture:
- `Closeable.close` is idempotent;
- consuming a map consumes its fields;
- `next`/`rest` give a fresh representative element, so a loop's second unfolding does not replay events on the first;
- handles created inside a lazy body are not deferred;
- `reduce` returns its last accumulator;
- `assoc` and map literals with one computed key, and singleton collections, set the representative element;
- when `merge`/`into`/`concat`/`vec`/`set`/`conj` move exactly one obligated handle, it becomes the result's element; the original binding still names it, so closing either one discharges the obligation (a first version rewrote obligations and broke closing the original, fixtures `merged-ctx-closed-by-with-open` and `conj-then-close-original`). With several handles nothing is recorded, so closing them through the result goes unseen.

Repair (`fix`, dry run, every patch re-verified): 12 of the 16 private true leaks in the six smaller services that have them get a verified patch, all of them applied on a branch and passing those services' tests. Each was also read by hand for semantics, for example that `jdbc/execute!` realises its rows before the inserted `with-open` closes the connection. Most use the `bind-inline` template, which binds a handle opened as a call argument and splits a `->` thread after the step that opens it; one, a JDBC connection, uses `finally`. Of the 4 left, 3 are exceptional-path leaks inside threads over `io/reader`. The fourth is a reader under a `clojure.data.xml` tree, refused because `data.xml/parse` is lazy and a zipper does not force it (the spec pack models both, after a hand review caught the first patch). Hand review found one wrong patch, verified by the analyser: it closed a stream right after handing it to a Closeable wrapper (`ReadableWorkbook`) that reads it lazily. Two fixes followed: an unspecified Closeable constructor now owns its arguments, which also removed that private false positive, and `bind-inline` never binds around a constructor (fixture `handed-to-plain-wrapper`, mutation-checked).

Analysis loss:
- 12 vars hit the path cap and 2 exceed the work budget (10⁶ steps), all in the two largest services;
- 2 private library namespaces and 1 aws-api namespace do not load because of missing optional dependencies;
- the largest service (749 files, 7.5k fns) takes 6.6–7.4 min on a quiet laptop, against about 4 min before laziness and bags. The budget change explains about one minute of it: the two functions the old 20 s limit cut off now run to completion. The rest of the gap is unexplained and not yet profiled; per-function step counts do not depend on the machine.

## 9. Open question

The frontend decision turns on whether loading target namespaces during analysis is acceptable. That covers your own monorepo in the editor (C) and, separately, unreviewed agent patches in the gate (B). If both are acceptable, F1 alone suffices; if B or C forbids it, F2 moves from M5 into M1 and becomes the primary frontend.
