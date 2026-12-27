# Symbolic components and frame laws

Technical specification for review, 2026-12-27. Parts 4–7 of the
[ADR 0037 migration](adr37-migration.md). Proposed shapes below show
ownership and contracts. Keep proof declarations separate from executable
definitions, with opaque public construction.

## 4. Representation

Extend `Belay.Core.Symbolic`. Reuse `Representation.γ`, `frontier`,
`Sound`, `Covers`, `Exact`, `Restricts` and `Observes`.

```lean
structure Candidate (State Component : Type) where
  witness : State
  components : List Component

abbrev Frontier (State Component : Type) :=
  List (Candidate State Component)
```

SQLite instantiates the types in Execution. Part 7 refines the initial
permutation representation. Fixed rows live in each image of the witness.
Use the existing `Bags.Assignment` restriction, edit and reconstruction
laws for the shared residual slots and occurrence pool.

```lean
structure ExecutionState where
  system : SqliteSystem
  allocation : AllocationState
  shared : SharedAnswers

abbrev RowLayout := List Row
abbrev LayoutAssignment := List (RowLocation × RowLayout)

inductive SqliteComponent where
  | permutation (slots : List Nat) (pool : List (List Value))
      (locations : List RowLocation)
  | alternatives (layouts : List LayoutAssignment)

abbrev SqliteCandidate := Candidate ExecutionState SqliteComponent
abbrev SqliteFrontier := Frontier ExecutionState SqliteComponent
```

Interpret a component **relative to its witness** as a predicate on
assignments of full physical row layouts. For a permutation, place one
permutation of the pool in the shared slots of every listed location.
Preserve each image's other rows and holes. Use this representation
only for eligible keys. For listed alternatives each entry assigns
the same set of locations exactly once, possibly with different tables
or payloads. A future constraint constructor can denote joint layouts
without listing them. No existential plugin registry is required.

A candidate denotes all complete systems reconstructed from its witness
by choosing one assignment per component. Preserve the rest of the
execution context. Uncertainty outside row layouts requires branching,
another justified representation or a gap. The empty product is the
witness. A frontier denotes the union, empty for an empty list. Duplicates
and list order do not affect denotation. Preserve distinct trace obligations.

Prove `WellFormed` separately. Require valid domains and occurrence
multiplicities, distinct slots, equal slot and pool sizes, existing
locations, exclusive whole-location ownership and witness membership.
Validate the old image before replacement. Prove order independence of
disjoint reconstruction. Prove separately against the history invariant
that **every** combination is possible. Disjoint ownership alone cannot
establish independence. Split candidates or use a joint component for
correlated choices. Keep coverage obligations outside candidates.

## 5. Component operations

Use ordinary functions with optional specialized implementations. For
a total mathematical predicate P, executable restriction accepts structured
evidence with that meaning. Start with a location, physical key and either
a complete payload or a projection on specified columns. Use the engine's
comparison and conversion semantics. The signatures show the small-result
case. Use a fold below for expensive answers.

| Operation | Return and law |
| --- | --- |
| `trySample` | Optional assignment. A returned witness belongs to the domain. Absence proves nothing. |
| `tryValidate` | Optional Boolean. A decision is true exactly for members. |
| `tryRestrict` | Optional list of alternatives denoting precisely the intersection with P. No procedure, an empty union and several alternatives are different results. |
| `tryObserve` | Optional pairs of observation and residual component. Their union is exactly the graph of the observation on the original domain. |
| `tryTransform` | Image under a specified data transformation. SQL callers prove its applicability, including errors and other effects. |

Direct restriction may avoid listing observations. If age 30 matches
Alice and Bob, keep both full occurrences as alternatives. Never combine
them as simultaneous components. Preserve duplicate multiplicity.
Component edits include pinning, replacement, removal and projection
where justified. Do not silently skip constraints or trigger effects.

Use a budgeted fold over answers with an accumulator and a consumer
returning continue or stop. Supply bounded-list helpers. Charge work
before expansion, including unsuccessful probes. Return evidence,
completion and any gap. A stop alone cannot certify exhaustion. Keep
the laws independent of storage and defer external resumability.

At candidate level split by alternatives, combine components under the
product law, materialize determined contents and eliminate obsolete
references. At frontier level deduplicate and regroup. For two candidates
differing in one component prefer a shared context established by the
producer. Otherwise prove equal context, including replies, counters,
snapshots, request obligations and history. Regrouping (A,A) and (B,B)
must never admit (A,B). Prove preservation of the union for every exact
change. Normalize cheap cases such as one remaining assignment, identical
unobservable occurrences, a singleton list or loss of the last dependency.
Discard contradictions before retaining a witness. No minimal form is required.

## 6. Footprints and dispatch

An agreement is a relation on input states. A read-only operation respects
it if agreement implies equal results, including when those results are
predicates. The executable description must imply the required agreement.

```lean
inductive ReadRequirement where
  | layout (loc : RowLocation)
  | bag (loc : RowLocation)
  | count (loc : RowLocation)
  | point (loc : RowLocation) (key : Int)

inductive Footprint where
  | known (reads : List ReadRequirement) (writes : List RowLocation)
  | wholeSystem
```

A layout includes physical keys. A bag preserves payload multiplicities.
A point includes absence. These requirements describe variable row data.
Hold other context fixed or include its dependencies when it can vary.
Combine reads by conjunction and possible writes by union. Layout implies
bag, count and points. Bag implies count. Preserve distinct points and
count with a point. Prove any simplification. Whole system dominates.

Query, Mutation and Schema compute pure dependencies from resolved plans,
including nested queries and initial sources. Execution maps their local
references into actual images. Keep lower modules independent of session
types. Account for intermediate changes in sequences. Traverse trigger,
index and foreign-key dependencies with a finite visited set. Fall back
on uncertainty, including cycles whose effects remain unknown. A sample's
access log cannot justify pruning. Defer dynamic refinements until measured
and proved. Cache dependencies only with evidence of a benefit.

For fixed inputs, prove the following relational equality for each frame.
A local result includes a reply and an update. Rebuild uses the original
state of **each** alternative. Extend the equation over failures, stopped
branches, scope, counters, visibility and all successor effects.

```text
run(s) = map ((reply, change) ↦ (reply, rebuild(s, change)))
             (localRun(extract(s)))
```

Implement locality with complete representatives and the ordinary evaluator.
Try a proved symbolic procedure first. Otherwise resolve relevant information,
propagate through joint components, run the evaluator, reconstruct the
frame and regroup. Reuse `Query.runOn_agrees` for current and nested sources.
Prove finer laws for eligible counts, unordered projections and point reads.
For writes include the target when its old data matters. Prove the whole
system fallback once. If enumeration fails, keep checked witnesses and a gap.
Prove composition, resolution soundness and coverage, frame and reconstruction
exactness, then dispatch soundness and conditional coverage for actual code.

## 7. Versions and transactions

Keep immutable `SqliteSystem` images authoritative. Retain committed files,
live connection/schema images and saved images. Extend `RowImage.saved`
with a frame identity distinct from SQL name. Resolve catalog names on use.
Transport renames and invalidate stale references even after name reuse.
Derive copy, discard, rename and removal from actual concrete transitions
through shared pure helpers or a verified description. No second transaction
implementation, permanent table IDs, global version graph or mandatory log.

For a point overwrite, resolve the displaced occurrence in every shared
image. Pin Alice in slot 1 of the saved and live witnesses. Write David
only in the live witness. Slots 2 and 3 still share Bob and Carol. A read
of Bob at 2 fixes both versions. Rollback restores Alice at 1 on this branch
and retains Bob at 2. Explore every eligible displaced occurrence. Carry
additional dependencies through the footprint. A derived copy refers to
the version it read, even after source modification or deletion.

S4A must specify the concrete frame stack separately before implementation.
Investigate BEGIN, outer SAVEPOINT, repeated names, ROLLBACK TO retaining
the nearest matching frame, RELEASE through that frame and outer commit.
Check deferred constraints, counters, TEMP, failures and statement lifetimes.
S4B follows actual restoration and publication through `publishSession`
and `notifyPeer` or their verified replacements. Keep private images private.
A failed commit need not publish. A file can outlive its creating handle.
Prove sharing, restriction, edit, rename, drop, rollback, release, commit,
peer visibility and normalization commute with concrete execution. Remove
obsolete locations when surviving dependencies and evidence permit it.
