module

public import Belay.Sqlite.Model.Query.Eval.Dependencies
public import Belay.Sqlite.Model.Query.Calm.PragmaRun
public import Belay.Sqlite.Model.Query.Steps.ListingAgreementLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedLaws
public import Belay.Sqlite.Model.Query.Steps.SourceOccurrenceAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.SourceOccurrenceAgreementLaws

public section

set_option doc.verso true

/-! Prove that agreement on the reads of a query and its nested blocks
preserves evaluation, possible results and permitted results. -/

namespace Belay.Sqlite.Model.Resolved

/-- For any two current databases, two optional initial databases and a
read, the required lookups agree. A current read compares {name}`Database.table`
on the current pair. An initial read compares the optional table lookups
through the initial pair. A pragma compares {name}`PragmaRows.rowsOn` on
the current pair. Two missing results agree. -/
@[expose] def QueryRead.Agrees (first second : Database) (before after : Option Database) :
    QueryRead → Prop
  | .current i => first.table i = second.table i
  | .initial i => before.bind (·.table i) = after.bind (·.table i)
  | .pragma rows => PragmaRows.rowsOn first rows = PragmaRows.rowsOn second rows

/-- For each source and pair of current and optional initial databases,
{name}`Source.Agrees` holds exactly when every read returned by
{name}`Source.dependency` satisfies {name}`QueryRead.Agrees`. No direct
lookup is required when the dependency is absent.
Proof sketch: inspect each source constructor. -/
theorem Source.dependency_iff (src : Source) (first second : Database)
    (before after : Option Database) :
    (∀ r ∈ src.dependency, r.Agrees first second before after) ↔
      src.Agrees first second before after := by
  cases src <;> simp [Source.dependency, Source.Agrees, QueryRead.Agrees]

/-- For every query, nested index, pair of current databases and pair of
optional initial databases, all reads in {name}`Query.dependencies` satisfy
{name}`QueryRead.Agrees` exactly when {name}`Query.Agrees` holds for the root
and for every nested query. An empty index adds no further condition.
Proof sketch: use list membership to identify the owning query and join.
Apply {name}`Source.dependency_iff` at that join in each direction. -/
theorem Query.dependencies_iff (q : Query) (nested : List Query) (first second : Database)
    (before after : Option Database) :
    (∀ r ∈ q.dependencies nested, r.Agrees first second before after) ↔
      q.Agrees first second before after ∧
        ∀ other ∈ nested, other.Agrees first second before after := by
  rw [← List.forall_mem_cons]
  constructor
  · intro h other member join source
    apply (Source.dependency_iff ..).mp
    intro r dep
    exact h r (List.mem_flatMap.mpr ⟨other, member, List.mem_filterMap.mpr ⟨join, source, dep⟩⟩)
  · intro h r listed
    obtain ⟨other, member, read⟩ := List.mem_flatMap.mp listed
    obtain ⟨join, source, dep⟩ := List.mem_filterMap.mp read
    exact (Source.dependency_iff ..).mpr (h other member join source) r dep

/-- For every query, common evaluation context, current and initial database
pairs and nested list, agreement on {name}`Query.dependencies` implies equal
{name}`Query.source` results. A disagreement imposes no conclusion.
Proof sketch: use root agreement in {name}`Query.source_agrees`. -/
theorem Query.source_dependencies (q : Query) (ctx : EvalContext) (first second : Database)
    (nested : List Query) (before after : Option Database)
    (h : ∀ r ∈ q.dependencies nested, r.Agrees first second before after) :
    q.source ctx first before = q.source ctx second after :=
  Query.source_agrees ctx first second before after q ((q.dependencies_iff ..).mp h).1

/-- For every query, common evaluation context, current and initial database
pairs, nested index and outer row, agreement on {name}`Query.dependencies`
implies equal {name}`Query.sourceAfter` and {name}`Query.subqueryRun` results
for each indexed query. A disagreement or a query outside the index
imposes no conclusion. Proof sketch: specialize {name}`Query.sourceAfter_agrees`
and {name}`Query.subqueryRun_agrees` to each nested member. -/
theorem Query.nested_dependencies (q : Query) (ctx : EvalContext) (first second : Database)
    (nested : List Query) (before after : Option Database) (outer : List Value)
    (h : ∀ r ∈ q.dependencies nested, r.Agrees first second before after) :
    ∀ other ∈ nested,
      other.sourceAfter ctx outer first before = other.sourceAfter ctx outer second after ∧
      other.subqueryRun ctx first outer before = other.subqueryRun ctx second outer after := by
  intro other member
  have same := ((q.dependencies_iff ..).mp h).2 other member
  exact ⟨Query.sourceAfter_agrees ctx first second before after outer other same,
    Query.subqueryRun_agrees ctx first second before after outer other same⟩

/-- For every query, clock, counters, parameters, database pairs and nested
index, agreement on {name}`Query.dependencies` implies equal
{name}`subqueryContext` at every depth. A disagreement imposes no conclusion.
Proof sketch: use agreement on every nested query in {name}`subqueryContext_agrees`. -/
theorem Query.subqueryContext_dependencies (q : Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (first second : Database) (nested : List Query)
    (before after : Option Database)
    (h : ∀ r ∈ q.dependencies nested, r.Agrees first second before after) (depth : Nat) :
    subqueryContext clock counters parameters first nested before depth =
      subqueryContext clock counters parameters second nested after depth :=
  subqueryContext_agrees clock counters parameters first second nested before after
    ((q.dependencies_iff ..).mp h).2 depth

/-- For every query, clock, counters, parameters, database pairs and nested
index, agreement on {name}`Query.dependencies` implies equal
{name}`statementContext` values. A disagreement imposes no conclusion.
Proof sketch: apply {name}`statementContext_agrees` to nested agreement. -/
theorem Query.statementContext_dependencies (q : Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (first second : Database) (nested : List Query)
    (before after : Option Database)
    (h : ∀ r ∈ q.dependencies nested, r.Agrees first second before after) :
    statementContext clock counters parameters first nested before =
      statementContext clock counters parameters second nested after :=
  statementContext_agrees clock counters parameters first second nested before after
    ((q.dependencies_iff ..).mp h).2

/-- For every query, clock, counters, parameters, database pairs and nested
index, agreement on {name}`Query.dependencies` implies equal {name}`Query.runOn`
results. A disagreement imposes no conclusion.
Proof sketch: apply {name}`Query.runOn_agrees` to the root and nested blocks. -/
theorem Query.runOn_dependencies (q : Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (first second : Database) (nested : List Query)
    (before after : Option Database)
    (h : ∀ r ∈ q.dependencies nested, r.Agrees first second before after) :
    q.runOn clock counters parameters first nested before =
      q.runOn clock counters parameters second nested after :=
  (q.dependencies_iff .. |>.mp h).elim
    (q.runOn_agrees clock counters parameters first second nested before after)

/-- For every query, clock, counters, parameters, database pairs and nested
index, agreement on {name}`Query.dependencies` implies equal
{name}`Query.possibleOn` results. A disagreement imposes no conclusion.
Proof sketch: use {name}`Query.possibleOn_agrees` on all blocks. -/
theorem Query.possibleOn_dependencies (q : Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (first second : Database) (nested : List Query)
    (before after : Option Database)
    (h : ∀ r ∈ q.dependencies nested, r.Agrees first second before after) :
    q.possibleOn clock counters parameters first nested before =
      q.possibleOn clock counters parameters second nested after :=
  (q.dependencies_iff .. |>.mp h).elim
    (q.possibleOn_agrees clock counters parameters first second nested before after)

/-- For every query, clock, counters, parameters, database pairs and nested
index, agreement on {name}`Query.dependencies` implies equality of the
{name}`Query.permittedOn` optional ranked results. A disagreement imposes no conclusion.
Proof sketch: use {name}`Query.permittedOn_agrees` on all blocks. -/
theorem Query.permittedOn_dependencies (q : Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (first second : Database) (nested : List Query)
    (before after : Option Database)
    (h : ∀ r ∈ q.dependencies nested, r.Agrees first second before after) :
    q.permittedOn clock counters parameters first nested before =
      q.permittedOn clock counters parameters second nested after :=
  (q.dependencies_iff .. |>.mp h).elim
    (q.permittedOn_agrees clock counters parameters first second nested before after)

end Belay.Sqlite.Model.Resolved
