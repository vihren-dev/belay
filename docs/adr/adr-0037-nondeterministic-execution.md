# ADR 0037 — Nondeterministic execution

Accepted by the owner and merged on 2026-12-26 in [PR 607](https://github.com/vihren-dev/belay/pull/607).
The [implementation record](../../plans/20261225-adr37.status.md) tracks N1–N6.
The signatures below describe contracts. Each milestone has its own technical
specification before implementation.

## Why this decision matters

A choice made while reading rows can change what a later statement sees.
Consider SQLite 3.51.0 with the following schema and data.

```sql
CREATE TABLE src(x INT, k INT);
CREATE INDEX idx_kx_desc ON src(k ASC, x DESC);
CREATE TABLE dst(x INT);
INSERT INTO src VALUES (10,0),(20,0);
INSERT INTO dst SELECT x FROM src ORDER BY k ASC LIMIT 1;
SELECT x FROM dst;
```

In the migration investigation SQLite chose 20. The model under test
offered only 10. Both rows tie on the ordering key. Looking for ambiguity
after applying the limit finds a single row and misses the choice.
Permuting that one row cannot repair the write.

The same issue arises when an application selects the first element of a
list and writes it back. A proof about a canonical ordering can then give
the wrong answer about the application. We need one semantics that carries
choices through queries, mutations, application code and observations.

## D1. What Belay promises

For each supported version and configuration, maintain one authoritative
meaning. Every actual execution within the supported scope must be admitted,
including implementation behavior that contradicts documentation. Record
version-specific anomalies and give them native regression tests.

We can admit extra executions. Document each deliberate widening, its reason
and its effect on proofs. For example, allowing either tied row avoids a
planner model. A universal proof over this wider set covers the actual runs.
A permitted result need not occur on a particular build. Excess alternatives
can hide conformance defects or prevent a uniqueness proof. Improve precision
by refinement. Keep evaluator capabilities and search policy separate.

## D2. Relational program semantics

Keep the free monad `Sql` as application syntax. Give commands a generic
step specification. For a state S, command c and its reply type R(c), use
the following mathematical contract, with trace annotations omitted.

```text
Outcome S R  = ret R S | unsupported Reason | diverged
Step s c     : ND (Outcome S R(c))
ND α         = α → Prop
total        : ∀ s c, ∃ o, Step s c o
```

Define execution inductively. A pure program returns its value and the
incoming state. For a command, choose any permitted outcome. On return,
run the continuation with that reply in that successor. Propagate each
other outcome directly. Concatenate the corresponding trace segments.
This is relational bind. Prove nonemptiness by induction using step
totality. Prove the unit and composition laws by decomposing executions
at the bind, then composing the same witnesses in the other direction.

Lift deterministic functions as singleton relations. Provide simplification
laws so deterministic proofs reduce to ordinary function evaluation.
Keep the existing predicate monad and the specialized bag abstractions.
Neither enumeration order nor a particular interpreter defines membership.

## D3. Failure, support and termination

- An SQL error is a returned reply. Pair it with the exact successor,
  including any retained writes. The script or caller decides how to proceed.
- An unsupported branch ends with an explicit gap. Keep its known prefix
  and continue other branches. A gap cannot establish a universal guarantee
  about the missing behavior. An empty set cannot stand for a gap.
- Model divergence explicitly. Start with finite host syntax. Keep trace
  prefixes available for future suspension and infinite computations.
- Fuel, timeouts and memory limits describe a search attempt. They cannot
  establish divergence, an SQL error or a semantic refusal.
- Preserve semantic error distinctions at the chosen interface. Exclude
  incidental diagnostic prose from equality.

## D4. Sharing and correlation

Bind once to share a local choice. Store persistent consequences in the
semantic state. Respect SQLite guarantees about reuse and reevaluation.
A materialized relation fixes its contents. Two scans can still use
different orders. Allow independent choices across invocations where
there is no stronger guarantee. Justify conservative independence when
correlations are unknown.

Use explicit choice identities only where ordinary binding and state
cannot express the required sharing. Keep symbolic bookkeeping outside
the concrete database. Prove that composition preserves correlation by
passing the same intermediate value and state to both sides of each bind.
Refining a choice requires preserving the assumptions of its consumers.

## D5. Observations

Parameterize the execution theory by event type. Record requests and
responses at the modeled interface, including inputs selected by host
branches. Keep implementation steps private. An observation is a pure
projection. Provide projections for returned values, interaction traces,
final states and combinations of these.

A streaming consumer can observe a prefix. Follow the actual stop, reset
or completion path and retain its effects. A prefix match alone says
nothing about the state after stopping. Distinguish a missing observation
from evidence that the consumer stopped.

Use `ND.Certain` on the image of returning executions. It requires exactly
one element. Total uniqueness additionally requires every execution to
return. Uniqueness among returns requires a return witness and agreement
of all returns. Divergence alone gives no witness. Account for unsupported
branches before claiming coverage. A unique full result has a unique
projection. The converse fails for a write with one success reply and
several successors.

## D5A–F. Inside a statement

### A. Execution boundaries

Keep a statement primitive for the application. Implement its body as a
composition of meaningful operations. Distinguish four questions.

| Boundary | Question |
| --- | --- |
| Syntax | What can the caller issue as one command? |
| Transaction | Which effects survive an error or rollback? |
| Observation | When can the caller see rows, counters or errors? |
| Scheduling | Where can another execution proceed? |

Separate invocation from body. The invocation supplies statement scope,
snapshots, conflict handling and counter rules. Nested bodies can run under
different rules. Reusing an insert operation inside table creation must
not start an independent top-level statement. Retain sequential execution.
Make any future suspension or scheduling points explicit.

### B. Operations

Keep pure Lean functions for ordinary deterministic computation. Provide
state access, compact nonempty choice domains, abnormal control flow and
unsupported outcomes. Distinguish local control transfer from a final
SQL reply. Allow scopes over nested computations. SQLite defines the
meaning of rollback and other database scopes. Share domain operations
where their contracts agree. Provide both streaming and buffering.

### C. Authoring and interpretation

Write effectful functions polymorphically over Lean typeclass capabilities.
Use standard abstractions where their laws fit. Supply instances that
construct explicit scoped free programs. This gives one body for readable
composition, inspection, proofs and evaluation. A fixed effect stack would
tie each operation to one interpretation. Capability arguments alone would
leave no common syntax for structural proofs and search.

```text
Program (Op : Type → Type 1) (Scope : Type → Type → Type 1) A
  return a
  call   (op : Op X) (next : X → Program … A)
  scoped (scope : Scope X Y) (body : Program … X) (next : Y → Program … A)
```

Start with one body per scope. Validate this against nested rollback,
early exit and interleaved production before fixing the interface. Give
the syntax compositional handlers. Begin with interpretation of this
syntax. Add direct interpreters when profiling or proof effort warrants it.

### D. Extension

Each concept owns its operations, scopes and semantic handlers. Compose
vocabularies explicitly in a concept that can import both. A query producer
takes a capability-polymorphic callback. Mutation supplies the write
consumer. This permits interleaving without a reverse import. Other engines
can add operations without extending a central SQLite instruction type.

### E. Proof boundary

Define primitive relations and choice domains independently of execution
algorithms. A composite program can itself specify an operation. Give
important composites independent public laws, especially where a second
characterization makes proofs easier or checks a translation. For example,
relate materialization to the source rows and the destination contents.

Prove handler composition and interpreter correctness by induction on the
program. For calls, use the primitive law and the continuation hypothesis.
For scopes, the handler law must preserve the body relation, including
abnormal exits, before applying the continuation hypothesis. Validate
specializations against this meaning. Testing the same enumerator against
itself cannot validate a primitive. Retain independent native tests.

### F. Adoption

Use one execution contract for lifted functions, explicit programs and
verified specializations. Start with `INSERT … SELECT` and
`CREATE TABLE … AS SELECT` (CTAS). Keep public mathematical names where
practical. Update callers and remove replaced paths as each family moves.
D14 assigns ownership and D15 gives the migration gates.

## D6. Query meaning and production

Retain [ADR 0035](adr-0035-composable-bag-results.md)'s independent
`ND (Ranked Row)` meaning for successful results. A bag describes multiplicity.
Ranks constrain order. Neither contains SQL errors. An effectful producer
can succeed on one branch and fail on another.

A producer can emit a row, let the consumer change state or stop, then
continue when requested. Buffering collects rows before replay. A failure
while generating a later row might precede the first write in the buffered
case. With streaming, a conflict on the first write might stop production
before that failure. Specify which behavior SQLite permits for each path.

For stable, effect-free, successful production with full demand, prove that
the collected lists are exactly the arrangements of the pure meaning where
the two contracts coincide. Show both inclusions by translating production
choices to query witnesses and back. Where a producer deliberately narrows
the pure meaning, prove inclusion and separately justify native coverage.
State the read, demand and fault assumptions at each bridge.

Make choices at the stage that consumes them. This includes first-row
selection in a scalar subquery and ties before offset and limit. Keep
alternatives compact. Prove invariance when a consumer ignores order, for
example by showing that swapping adjacent tied rows preserves the result.
Check effects and faults too before eliminating a choice. Retain efficient
SELECT evaluation where these laws apply.

## D7. Persistent state

Each execution has an ordinary concrete system state. Uncertainty denotes
a set of executions. Never take independent products of possible field
values, replies and successors. Carry the entire transaction and connection
context through writes, triggers and foreign-key actions.

Deduplicate identical states where the observation permits it. Include all
future-observable components such as counters, temporary objects and saved
transaction states. Keep distinct trace obligations even when states agree.
Merging unequal states requires equivalence for all relevant continuations
or a proof for the particular remaining context.

Rollback restores the components specified by the engine. A read before
rollback can constrain a table that survives it. Keep that information by
rolling back each compatible execution with its own snapshot. State
invariants at the boundaries where they hold. A deferred constraint may
hold at commit without holding after each row.

## D8. Application interface

| Operation | Contract after migration |
| --- | --- |
| `query` | `Script → Sql (Except Nat (List Row))`. The continuation receives each permitted concrete list or error. |
| `queryBag` | Derived by forgetting order in each successful list. Keep multiplicity and errors. |
| `single` | Keep the convenient optional scalar. Add a variant that preserves SQL errors separately from an absent scalar. |
| `send` | Change `Sql (List Output)` to `Sql (List Reply)`. Preserve conveniences such as `allOk`. |
| Sample runner | Follow one permitted execution. Report any inability to produce one explicitly. |

Here a row is a list of values. `Reply` conveys the actual response,
including rows, completion information or an SQL error. `Output` can
describe many possibilities internally. Passing that descriptor as an
extra application branch would change the program.

For example, comparing the list from an unordered two-row query to
`[[1], [2]]` can return either Boolean. A continuation that inserts the
first value must insert the one from that very list. Port proofs whose
claims still hold. Revisit proofs that used a canonical sample as a
universal result. Users need no advance classification of their queries.

## D9. Certificates

For each choice, specify its domain and a witness validation relation.
Use a permutation of occurrences for a traversal, a selected member for
a finite choice and structured query certificates where appropriate.
Validate a proposed permutation directly, including duplicates. Never
generate all permutations to check one. Compose witnesses through calls,
scopes and continuations against the state reached so far. Reuse shared
values through the program itself.

Prove separately that every accepted witness gives a semantic execution
and, where claimed, that every execution has a witness. Neither proves
that a finder will discover one within a budget. A finder can be untrusted.
Revalidate persisted witnesses against the relevant inputs and semantics.
Keep persistence optional. The default policy can choose a permitted
execution directly without allocating a certificate.

## D10. Symbolic representations

A `Representation Symbolic Concrete` supplies a denotation
`γ : Symbolic → ND Concrete`. Use specialized representations with a
shared proof contract. For an exact representation the following laws
apply, with unions over all returned candidates when necessary.

| Operation | Required denotation |
| --- | --- |
| Transform | Relational image of γ under the concrete operation, including outcomes |
| Restrict by evidence | Intersection of γ with the compatible executions |
| Observe | Image of γ under the observation |
| Concretize | Each extracted witness belongs to γ. Complete enumeration additionally covers γ. |

Mark the direction of every approximation. A superset can exclude an
impossible observation or prove agreement given existence. It cannot
establish a witness by membership alone. A subset can supply witnesses,
including two different results. Its exhaustion cannot exclude missing
possibilities. Prove the relevant inclusion through each composition.

Start with delayed rowid assignments for CTAS. For distinct unordered
source rows and consecutive rowids, represent a bijection from slots to
row occurrences. Reading Alice at slot 1 restricts the bijections. Repeating
that read must give Alice. Preserve duplicate occurrences and any order
constraints. Prove restriction in both directions by removing a compatible
slot and occurrence and reinserting them into a residual assignment.
Check updates against the same assignments. Fall back to concrete execution
or report incomplete coverage when an operation lacks a symbolic law.

## D11. Checking recordings

Keep a frontier of compatible concrete and symbolic candidates. Dispatch
to specialized procedures with a simple fallback. Track three facts
independently for each prefix.

1. Does a validated execution match the observations?
2. Do we cover the possible observations for the question under test?
3. Do we cover the successors needed for the continuation?

A unique completion reply can leave many successors. One matching
successor cannot justify rejecting a later read. Charge limits before
expanding alternatives. Propagate gaps until a proof excludes the missing
branches or a complete reconstruction restores coverage.

| Question | Positive evidence | Contrary evidence | Insufficient evidence |
| --- | --- | --- | --- |
| Conformance | A compatible witness gives `permitted` | Complete exclusion gives `forbidden` | `undecided` |
| Uniqueness | Existence and full agreement under the chosen termination contract give `unique` | Two distinct permitted observations give `multiple` | `undecided` |

For operation uniqueness, condition on earlier compatible observations
and the current request. Exclude its recorded response and all later
evidence. Whole-program uniqueness starts from the initial conditions.
Later responses can guide search for a witness to the history being
checked. Preserve the verdicts for earlier prefixes.

For example, copy Alice and Bob in unspecified order into a fresh table,
with distinct names and no intervening changes. Observe replies only.

| Request | Recorded reply | Conformance | Operation uniqueness |
| --- | --- | --- | --- |
| CTAS | Success | permitted | unique |
| Count rows | 2 | permitted | unique |
| Read rowid 1 | Alice | permitted | multiple |
| Read rowid 1 again | Bob | forbidden | unique |

The first read fixes the last answer to Alice. Filtering by Bob before
asking about uniqueness would lose this distinction.

Belay owns verified reasoning and validation. The external checker owns
recording traversal, heuristics and resource policy. Keep existing verdicts.
Change recording schemas or protocols only for a demonstrated need.

## D12. Verification

For a postcondition Q on returns, traces and states, define total `wp`
by requiring every execution to return and satisfy Q. Liberal `wlp`
also admits divergence. Both reject unsupported outcomes. A returned
SQL error satisfies a postcondition only if the postcondition allows it.
Prove equivalence with compositional predicate transformers by induction.
The command case quantifies over each step and applies the induction
hypothesis to its continuation with the accumulated trace.

Derive Hoare rules with preconditions and two-state postconditions by
binding the initial state. Lift invariant and frame laws through bind
by applying each premise to every intermediate successor. Provide concrete
decisions, simplification lemmas, public semantic laws and the underlying
relations for general proofs.

Full equivalence compares sets of executions including traces and final
contexts modulo incidental diagnostics. Observational equivalence compares
their specified projections with the stated treatment of stopped branches.
Contextual equivalence quantifies over admissible continuations and their
observations. Equality of sample runs is unnecessary and insufficient.

Under an explicit precondition, refinement includes each concrete behavior
in the abstract behaviors at the chosen observation. For different state
types, give a simulation relating initial states and matching successors.
Carry termination and support obligations for total correctness. Transfer
universal guarantees by mapping each concrete run to an abstract witness
and applying the abstract postcondition. Projection alone transfers only
properties that factor through it. Existential claims need a witness in
the other direction.

## D13. Performance

A sample needs a permitted choice. Computing it must not require a proof
of determinism. Preserve cheap deterministic paths. First remove avoidable
work such as factorial enumeration. Prefer one implementation that is fast
and easy to prove. If necessary, retain a simple definition and prove a
faster replacement equal for `@[csimp]`. Refinement or agreement on one
sample is insufficient for compiler substitution. A specialized interpreter
can have a narrower role with the corresponding D9 or D10 proof.

Extend the existing external ADR10 benchmarks and profiles. Measure sample
execution, membership, uniqueness, witness validation, exploration and
symbolic operations separately. Track proof checking and compilation too.
Record durations, counts, sizes and applicable limits and coverage. Match
input state, consumed rows, errors, effects and work per iteration. Guard
against measuring early refusal or an empty workload. Include tied limits,
unordered copies, repeated rowid probes and real migrations. Profile
regressions continuously using existing instrumentation where possible.

Aim in the near term for at most ten times native duration for comparable
sample and routine conformance work. This is a target, not a release gate.
Native execution of one plan does not measure exhaustive search.

## D14. Ownership

Extend [ADR 0036](adr-0036-concept-modules-and-encapsulation.md) with a
Lake package in this repository. Arrows below point to dependencies.

```text
Belay.Core.Effects  ──→ Belay.Core.Nondeterminism ←── Belay.Core.Symbolic
```

- `Nondeterminism` owns D2–D5 and the generic D12 theory.
- `Effects` owns the internal language, capabilities and generic interpreter
  laws. The public application language remains engine-specific.
- `Symbolic` owns representation theory. Put concrete algorithms next to
  the concepts whose operations they implement.
- Keep SQLite `Bags` and `Certificates` in the model. Move general production
  responsibility from mutation code into `Query`. Both `Query` and `Mutation`
  can use effects below `Execution`.

Extend the concept dependency, encapsulation and executable versus proof
checks across packages. Share verification infrastructure first. Require
an established common contract before sharing database semantics. Leave
syntax, catalogs and transaction rules with each engine. This design adds
no DBLib or Mathlib dependency.

## D15. Delivery and acceptance

Resume M7.2 design after approval. Complete N1 through N4 in order before
implementing M7.2. Keep the model working and tested at every transition.
Adapt the checker safely with each breaking change. N5 can proceed alongside
M7.2 after N4. Develop N6 against actual CTAS workloads during M7.2.
Each milestone has a separately reviewed specification and acceptance tests.

| Milestone | Acceptance condition | Engineering days |
| --- | --- | ---: |
| N1. Foundations | Shared package, total relations, traces, deterministic lifting and predicate laws support engine-independent examples. Existing ND clients still work. | 3–6 |
| N2. Internal language | Interpret the same scoped program mathematically and executably. Prove correspondence for representative nested scopes, rollback and sharing. | 5–10 |
| N3. Public execution | Each permitted concrete query answer reaches the host continuation with the right state. Port application proofs and preserve fast sampling. | 5–10 |
| N4. Production | Prove applicable query bridges. Migrate INSERT SELECT including partial failure. Admit both tied rows in the opening example and exclude other values. | 7–14 |
| N5. Checker | Replay existing recordings with independent verdicts. Exercise multiple successors, missing coverage, budgets and recovery. | 4–8 |
| N6. Symbolic execution | Prove delayed assignment operations. Match exhaustive small cases and process populated backup, restore and read workloads without factorial enumeration. | 7–15 |

These preliminary estimates exclude SQLite-specific M7.2 work. They total
20–40 engineering days through N4 and 31–63 through N6. Waiting for all six
would delay validation against the intended workload. Building CTAS on the
existing traversal would reproduce the opening problem.

Audit existing operations for hidden choices. Require a justification for
each deterministic lift. Until a family is sound, explicitly mark affected
cases unsupported. Track capability effects under the
[simplification goal](../development/lean-simplification-goal.md).
This decision authorizes no blanket capability loss.

For each milestone, combine Lean laws, bounded exhaustive comparisons,
native SQLite differential tests and performance regressions as applicable.
Keep permanent cases for unordered lists, ties, limits and offsets, scalar
subqueries, host branches, query-driven writes, sharing and reevaluation,
fault ordering, partial writes, rollback, correlated reads, incomplete
search and symbolic agreement. Turn research counterexamples into tests.
Use upstream Tcl cases where available and supplement with focused native
examples. Include a populated migration that creates a temporary backup,
restores it and drops it in one continuous run.

Defer a general solver, sophisticated search infrastructure, concurrent
scheduling, infinite host programs, separation logic and general contextual
equivalence automation. Further conversions and optimizations require a
concrete workload or proof need.

## Earlier decisions

The linked amendments took effect with PR 607. They preserve historical
evidence and scope the changes to the execution contracts above.

- [0006](adr-0006-model-boundary-and-execution-levels.md) and
  [0012](adr-0012-query-semantics.md) cover statement effects and traversal.
- [0017](adr-0017-user-surface.md), [0018](adr-0018-surface-sql.md) and
  [0019](adr-0019-guide-sql.md) cover application replies and consumers.
- [0027](adr-0027-compositional-select-proofs.md) and
  [0033](adr-0033-exact-step-rules.md) cover proof rules.
- [0034](adr-0034-bag-results.md) and [0035](adr-0035-composable-bag-results.md)
  cover bag results, production and evidence.
- [0036](adr-0036-concept-modules-and-encapsulation.md) covers ownership.
