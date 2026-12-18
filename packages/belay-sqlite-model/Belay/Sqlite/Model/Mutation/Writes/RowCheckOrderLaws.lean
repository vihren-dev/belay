module

public import Belay.Sqlite.Model.Mutation.Writes.RowCheckOrder
import all Belay.Sqlite.Model.Mutation.Writes.UpsertRun
import all Belay.Sqlite.Model.Mutation.Writes.RowCheckOrder

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.LiteralData

/-- For all predicates {lit}`keep` and {lit}`test` over a list: no element passes {lit}`keep` and
{lit}`test`, and no element fails {lit}`keep` and passes {lit}`test`, exactly when no element
passes {lit}`test`. Proof sketch: by cases on {lit}`keep` of each element. -/
theorem findIdx?_split_eq_none_iff {α : Type} (list : List α) (keep test : α → Bool) :
    (list.findIdx? (fun x => keep x && test x) = none ∧ list.findIdx? (fun x => !keep x && test x) = none) ↔
      list.findIdx? test = none := by
  simp only [List.findIdx?_eq_none_iff]
  constructor
  · intro ⟨kept, other⟩ x member
    cases found : keep x
    · simpa [found] using other x member
    · simpa [found] using kept x member
  · intro none
    exact ⟨fun x member => by simp [none x member], fun x member => by simp [none x member]⟩

/-- For every function {lit}`kindOf` to {name}`ColumnKind` and predicate {lit}`test` over a
list: for each of the three kinds, {lit}`find?` finds no element of the kind that passes
{lit}`test`, exactly when it finds no element that passes {lit}`test`. Proof sketch: by cases on
the kind of each element. -/
theorem find?_kinds_eq_none_iff {α : Type} (list : List α) (kindOf : α → ColumnKind) (test : α → Bool) :
    (list.find? (fun x => kindOf x == .ordinary && test x) = none ∧
      list.find? (fun x => kindOf x == .virtual && test x) = none ∧
      list.find? (fun x => kindOf x == .stored && test x) = none) ↔ list.find? test = none := by
  simp only [List.find?_eq_none]
  constructor
  · rintro ⟨ordinary, virtual, stored⟩ x member
    cases found : kindOf x
    · simpa [found] using ordinary x member
    · simpa [found] using virtual x member
    · simpa [found] using stored x member
  · intro none
    exact ⟨fun x member => by simp [none x member], fun x member => by simp [none x member],
      fun x member => by simp [none x member]⟩

/-- For every table: {name}`notNullFailures` is empty exactly when {name}`allNullFailures` is
empty. Proof sketch: for each row, the ordinary and the generated columns cover each column
({name}`findIdx?_split_eq_none_iff`). -/
theorem notNullFailures_eq_nil_iff (table : Table) : notNullFailures table = [] ↔ allNullFailures table = [] := by
  simp only [notNullFailures, allNullFailures, nullFailuresWhere, List.append_eq_nil_iff, List.filterMap_eq_nil_iff,
    Option.map_eq_none_iff, ← forall_and]
  refine forall_congr' fun row => imp_congr_right fun _ => ?_
  simpa [nullColumn] using findIdx?_split_eq_none_iff (table.shape.columns.zip row.values)
    (fun pair => pair.1.kind == .ordinary) (fun pair => pair.1.notNull && pair.2 == .null)

/-- For every table: {name}`earlyTypeFailures` and {name}`lateTypeFailures` are both empty exactly
when {name}`allStrictFailures` is empty. Proof sketch: with or without a generated column, the two
lists hold the failures of the three kinds of columns, which cover each column
({name}`find?_kinds_eq_none_iff`). -/
theorem typeFailures_eq_nil_iff (table : Table) :
    (earlyTypeFailures table = [] ∧ lateTypeFailures table = []) ↔ allStrictFailures table = [] := by
  have kinds : (strictFailuresOf .ordinary table = [] ∧ strictFailuresOf .virtual table = [] ∧
      strictFailuresOf .stored table = []) ↔ allStrictFailures table = [] := by
    simp only [strictFailuresOf, allStrictFailures, List.filterMap_eq_nil_iff, Option.map_eq_none_iff, ← forall_and]
    refine forall_congr' fun row => imp_congr_right fun _ => ?_
    simpa [strictColumn] using find?_kinds_eq_none_iff ((table.shape.columns.zip row.values).zipIdx)
      (fun entry => entry.1.1.kind) (fun entry => !entry.1.1.strictType.all (·.fits entry.1.2))
  rw [← kinds]
  unfold earlyTypeFailures lateTypeFailures
  split <;> simp only [List.append_eq_nil_iff, true_and, and_left_comm, and_comm]

end Belay.Sqlite.Model.LiteralData
