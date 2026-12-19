module

public import Belay.Sqlite.Model.Forms.QueryTests
import all Belay.Sqlite.Model.Forms.QueryTests

public section

set_option doc.verso true

/-! Characterize a first table source independently of query evaluation. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every position, {name}`QuerySource.first` gives an inner source for the table
at that position with no join condition.
Proof sketch: expand the constructor at the given table position. -/
theorem QuerySource.first_eq (position : Nat) :
    QuerySource.first position = { kind := .inner, source := .table position, condition := none } := by rfl

/-- For every compound, {name}`Compound.terms` lists the first operand followed by each
remaining operand in order. Proof sketch: unfold the projection of the operand indices. -/
theorem Compound.terms_eq (compound : Compound) :
    compound.terms = compound.first :: compound.rest.map (·.2) := by rfl

/-- {name}`Source.isEach` returns {lit}`true` for every {lit}`json_each` source and
{lit}`false` for every other source. Proof sketch: inspect each source constructor. -/
theorem Source.isEach_eq (source : Source) :
    source.isEach = match source with
      | .each .. => true
      | .table _ | .initialTable _ | .subquery .. | .pragma _ => false := by cases source <;> rfl

/-- If a query reads no initial data, none of its joins uses an initial table.
Proof sketch: the test on the source list excludes each such table. -/
theorem Query.no_initial_source {query : Query} (unused : query.readsInitial = false)
    {join : QuerySource} (member : join ∈ query.sources) (position : Nat) :
    join.source ≠ .initialTable position := by
  simp only [Query.readsInitial, List.any_eq_false] at unused
  have absent := unused join member
  intro eq
  simp [eq, Source.isInitial] at absent

/-- If a query reads no current data, its joins use neither current tables nor pragmas.
Proof sketch: either constructor would make the source test succeed. -/
theorem Query.no_current_source {query : Query} (unused : query.readsCurrent = false)
    {join : QuerySource} (member : join ∈ query.sources) :
    (∀ position, join.source ≠ .table position) ∧ (∀ rows, join.source ≠ .pragma rows) := by
  simp only [Query.readsCurrent, List.any_eq_false] at unused
  have absent := unused join member
  constructor <;> intro _ eq <;> simp [eq, Source.readsCurrent] at absent

end Belay.Sqlite.Model.Resolved
