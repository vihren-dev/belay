# Verified SQLite exploration — technical specification and migration

For review, 2026-12-27. Implements the design in the
[ADR 0037 amendment](../adr/adr-0037-nondeterministic-execution.md).
This document sets the acceptance contract for future work. The
[N6 record](adr37-n6.md) describes the present single-group dispatcher.

| Parts | Contract |
| --- | --- |
| 1–3 | [Typed requests, identity, lifetime and four interpreters](adr37-requests.md) |
| 4–7 | [Components, operations, footprints and transactions](adr37-components.md) |
| 8–9 | [Public exploration, evidence and verdicts](adr37-exploration.md) |
| 10 | External consumer boundary below. The recording adapter owns the wire specification. |
| 11 | Delivery order, review units and gates below. |

The examples specify intended interfaces and theorem obligations.
Check the signatures in Lean during their stages. Preserve current
application claims and deterministic fast paths. Keep one ordinary
SQL semantics. The verified path must reach the deployed coordinator.
Use separate proofs about executable functions. Prefer simple fast code.
For a faster equal function prove equality before compiler substitution.
For different representations prove equal denotations and invoke explicitly.

## Package boundaries

Use [ADR 0036 D2.4](../adr/adr-0036-concept-modules-and-encapsulation.md)
and [ADR 0037 D14](../adr/adr-0037-nondeterministic-execution.md#d14-ownership).
Keep Nondeterminism unchanged by operational policy. Both Effects and
Symbolic depend on it. Combine the two in their consumers. Put assignment
algorithms in SQLite Bags and request policy at the relevant engine
operation. Query, Mutation and Schema own their dependency and frame
proofs. Execution coordinates complete systems. The SQLite surface
exposes exploration without exporting representation constructors.

## 10. External consumer boundary

Belay owns compatible histories, environmental quantification, exploration,
validation, coverage, recovery guarantees and verdicts. The external
consumer supplies operations, observations, resource limits and evidence.
It owns recording traversal, batching, policy, storage, snapshot acquisition,
deadlines, reporting and independent expectations. Neither side depends
on an agent to establish semantic facts.

Translate operation identity to an invocation root. Accept per-step
clock evidence and established fixed readings. Treat ambiguous historical
associations as unknown. Do not equate generator evidence with particular
random draws. Preserve step, reset and finalize distinctions. Carry
state across batches. Check the same operation and whole-interaction
projections through the public functions and the external consumer.
An imported snapshot cannot upgrade the earlier history by itself.

## 11. Delivery and review units

Retain the N1–N4 laws and verified assignment algorithms. Replace N5–N6
paths incrementally. Each independently reviewable stack must leave a
working model and a compatible external consumer pinned to exact revisions.
Remove replaced code and migrate callers at cutover. Use pinned historical
trees for comparisons. Use AGY for Codex reviews. Prefer merging completed
stages before adding dependent stacks. The review units below can move
with actual proof and package boundaries.

```text
S0 → S1 and S2 → S3 ─┐
                     ├→ S4B → S5 → S6 → resume M7.2 implementation
          S4A ───────┘
```

S1 and S2 can run in parallel. S4A investigation can overlap either.
Coordinate edits to shared execution code on one integration path.
Recorder, benchmark and later design work can proceed alongside their
dependencies. M7.2 design can continue. Estimates are engineering days,
not elapsed agent time. The total is 50–92 days. The largest uncertainty
is end-to-end proofs in S3–S5.

### S0. Baselines · 2–4 days

Pin the model, SQLite builds, policies, workloads and external consumer.
Keep a seeded differential generator with reproducible failing inputs.
Compare complete traces **paired with** successors on small systems.
Deliberately omit a dependency and demonstrate detection. Fix the case
where a determined component blocks the next free copy. Preserve the
reference results before the fix.

Record the current Tcl evaluations, clock gaps and continuous Karakeep
migration, including empty and populated cases. Use the same seeds,
inputs, limits, recovery settings and comparison projections at S6.
Measure indexed rebuilds through twelve independent two-order copies,
unordered copies, correlated reads, partial projections, shared restore,
rollback and deterministic SQL. Separate sampling, validation, enumeration,
exclusion and uniqueness. Count candidate growth, probes, resolutions
and ordinary evaluator calls in the benchmark infrastructure.

### S1. Representation · 5–9 days

Review units are generic representation laws, SQLite layouts and
reconstruction, restriction and observation, regrouping and normalization,
then integration into the supported path. Parameterize over the state so S1 can start with
the current system and integrate S2 allocation when both land. Remove the single-group limit.
Run multiple components and the three-name example in D10. Check all
36 combinations, 12 after equality, four after observing Alice and no
impossible cross-pair. Keep existing point and assignment tests. Require
witness membership and denotational equivalence of exact regrouping.

### S2. Requests and clock · 7–12 days

Review identity and typed requests, interpreter laws, SQLite production
choices, then external inputs and time. Coordinate the optional clock
step field and recorder tests with the consumer. Stage new evidence with
a capable reader before enabling capture by default. Verify all four
interpretations, replay after removal of unrelated invocations, fresh
requests across rollback and the native clock cases. Keep ordinary SQL
fast. Check all claims that previously quantified over statement clocks.

### S3. Dispatch · 10–18 days

Review generic frame theory, resolved dependencies, SELECT lifting,
whole-system fallback and coordinator, INSERT SELECT and materialization,
plain UPDATE and DELETE, then indirect dependencies and integration proofs.
Retain uncertainty across unrelated operations. Check counts and eligible
point reads without full layout enumeration. Cover subqueries, trigger
writes, cascading keys, partial failures and unknown dependencies.

**Checkpoint after SELECT and INSERT SELECT.** Demonstrate both against
ordinary evaluation. If frame proofs require a second implementation of
operators or substantial duplicate semantics, pause expansion and reassess
the affected design. Require verified fallback and specialized paths.
Show that a scalar extension can use existing laws without a symbolic twin.

### S4A. Concrete savepoints · 6–12 days

The current `SqlStateData.snapshot` is optional storage. It cannot represent
arbitrary nesting. Investigate upstream Tcl tests and native SQLite before
preparing a **separate specification for owner approval**. This document
does not authorize concrete savepoint implementation. Cover repeated
names, transaction boundaries, RELEASE and failed release, deferred keys,
counters, schema changes, TEMP, prepared statements and connection visibility.
Verify concrete behavior independently before symbolic integration.

### S4B. Shared versions · 8–14 days

Review frame locations, shared residual assignments and edits, transaction
transport, schema and peer visibility, then integration proofs. Test
repeated rollback to the same frame, duplicate savepoint names, DROP and
recreate, edit then rollback, rename, copy surviving source deletion,
two connections, private TEMP, busy commit, partial failure and different
restored states behind the same reply. Every supported boundary needs
proved transport or the verified fallback.

### S5. Exploration · 8–15 days

Review public state and operations, observations and consumption, evidence
and coverage, history and verdict proofs, then replay and recovery.
Integrate the new consumer protocol, migrate lifecycle and streaming calls,
remove private semantic decisions and compare historical runs. Keep one
reader for old unscoped and new scoped evidence. Separate replay failures
from model contradictions. Compare direct Lean and external verdicts.
Explain every change in a definitive verdict, including lost coverage.

### S6. Completion · 4–8 days

- Compare at least 10,000 seeded small programs, with triggers, foreign
  keys, transactions and two connections. Report gaps separately from
  complete comparisons. Explain every discrepancy. Detect injected
  footprint faults by a failed proof or a test.
- Keep at most two candidates after twelve independent rebuilds. Target
  at least 10× lower elapsed time. Check eight-row correlated copies by
  point observations without gaps or exhaustive layouts. Count and point
  membership over 1,000 unresolved rows must avoid factorial enumeration.
  Repeated reads must preserve earlier restrictions.
- Repeat S0 under matching conditions. Compare repeated medians and
  variability. Investigate reproducible deterministic slowdowns above
  10%. Require no material unexplained regression. The broader goal of
  running within 10× native SQLite time is not a completion condition.
- Preserve supported Tcl workloads and at least the baseline populated
  Karakeep coverage. Record the first gap and distinguish conditional
  segments. Explain losses and require owner approval for capability cuts.
- Complete the proof obligations for actual public calls. Check ADR 0036
  imports, remove superseded machinery, update public documentation and
  [size and retention measurements](../development/lean-simplification-goal.md).
  Run the complete provider and consumer suites. Publish the S0/S6
  comparison and outstanding limitations before resuming M7.2 implementation.
