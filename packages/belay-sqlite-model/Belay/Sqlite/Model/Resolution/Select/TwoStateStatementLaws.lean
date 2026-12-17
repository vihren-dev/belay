module

public import Belay.Sqlite.Model.Resolution.Select.TwoStateStatement
import all Belay.Sqlite.Model.Resolution.Select.TwoStateStatement

public section

set_option doc.verso true

/-! Reads of the initial database include each subquery of a statement. -/

namespace Belay.Sqlite.Model

/-- For every query and subqueries, if the statement {lit}`query subqueries` reads no initial database, then
neither does the query and neither does any subquery. Proof sketch: unfold {name}`Resolved.Statement.readsInitial`;
a disjunction that is false has two false sides, and a failed {lit}`any` has a false test for each member. -/
theorem Resolved.Statement.readsInitial_query {query : Resolved.Query} {subqueries : List Resolved.Query}
    (plain : (Resolved.Statement.query query subqueries).readsInitial = false) :
    query.readsInitial = false ∧ ∀ other ∈ subqueries, other.readsInitial = false := by
  simp only [Resolved.Statement.readsInitial, Bool.or_eq_false_iff, List.any_eq_false] at plain
  exact ⟨plain.1, fun other found => by simpa using plain.2 other found⟩

end Belay.Sqlite.Model
