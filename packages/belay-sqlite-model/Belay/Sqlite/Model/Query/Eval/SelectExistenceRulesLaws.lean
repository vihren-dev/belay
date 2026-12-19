module

import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryLaws
import all Belay.Sqlite.Model.Query.Eval.SelectProjectionRulesLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleResults

public section

set_option doc.verso true

/-! The existence and emptiness rules of a SELECT without a window (ADR 0027 D1): for a query
without aggregation, {lit}`DISTINCT`, a compound or a window, each result that the model permits
has a row exactly when {lit}`WHERE` keeps a row, and has no row exactly when {lit}`WHERE` keeps
none. They follow from the projection rules ({lit}`SelectProjectionRules.lean`). -/

namespace Belay.Sqlite.Model.Resolved

/-- Plain existence rule: for every context, query that is no compound and has no {lit}`DISTINCT`,
aggregation, {lit}`OFFSET` or {lit}`LIMIT`, and rows, each result that the model permits has a row
(the bag of its rows, {name}`Bags.Ranked.toBag`, is not empty) exactly when {lit}`WHERE` keeps
some row: a row of the rows for which the condition, if any, is true. Proof sketch: each result
has as many rows as {lit}`WHERE` keeps ({name}`Query.card_toBag_of_mem_possibleResults_plain`),
and the model permits some result ({name}`Query.possibleResults_ne_nil`). -/
theorem Query.forall_possibleResults_ne_nil_plain {context : EvalContext} {query : Query}
    {rows : List (List Value)} (single : query.compound = none) (noDistinct : query.distinct = none)
    (plain : query.aggregate = false) (offset : query.offset = 0) (limit : query.limit = none) :
    (∀ result ∈ query.possibleResults context rows, result.toBag.card ≠ 0) ↔
      ∃ row ∈ rows, query.filter.all (fun condition => truthy (condition.eval context row)) = true := by
  have kept (result : Bags.Ranked (List Value)) (member : result ∈ query.possibleResults context rows) :
      result.toBag.card ≠ 0 ↔ filtered context query rows ≠ [] := by
    rw [Query.card_toBag_of_mem_possibleResults_plain single noDistinct plain offset limit member, Ne,
      List.length_eq_zero_iff]
  have someKept : filtered context query rows ≠ [] ↔
      ∃ row ∈ rows, query.filter.all (fun condition => truthy (condition.eval context row)) = true := by
    constructor
    · intro nonempty
      obtain ⟨row, member⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨row, (mem_filtered context query rows row).mp member⟩
    · rintro ⟨row, inRows, holds⟩
      exact List.ne_nil_of_mem ((mem_filtered context query rows row).mpr ⟨inRows, holds⟩)
  rw [← someKept]
  constructor
  · intro every
    obtain ⟨result, member⟩ := List.exists_mem_of_ne_nil _ (Query.possibleResults_ne_nil context query rows)
    exact (kept result member).mp (every result member)
  · exact fun some result member => (kept result member).mpr some

/-- Plain emptiness rule: for every context, query that is no compound and has no {lit}`DISTINCT`,
aggregation, {lit}`OFFSET` or {lit}`LIMIT`, and rows, each result that the model permits has no row
(the bag of its rows, {name}`Bags.Ranked.toBag`, is empty) exactly when {lit}`WHERE` keeps no row:
for each row of the rows, the condition is present and not true. Proof sketch: each result has as
many rows as {lit}`WHERE` keeps ({name}`Query.card_toBag_of_mem_possibleResults_plain`), and the
model permits some result ({name}`Query.possibleResults_ne_nil`). -/
theorem Query.forall_possibleResults_eq_nil_plain {context : EvalContext} {query : Query}
    {rows : List (List Value)} (single : query.compound = none) (noDistinct : query.distinct = none)
    (plain : query.aggregate = false) (offset : query.offset = 0) (limit : query.limit = none) :
    (∀ result ∈ query.possibleResults context rows, result.toBag.card = 0) ↔
      ∀ row ∈ rows, query.filter.all (fun condition => truthy (condition.eval context row)) = false := by
  have kept (result : Bags.Ranked (List Value)) (member : result ∈ query.possibleResults context rows) :
      result.toBag.card = 0 ↔ filtered context query rows = [] := by
    rw [Query.card_toBag_of_mem_possibleResults_plain single noDistinct plain offset limit member,
      List.length_eq_zero_iff]
  have noneKept : filtered context query rows = [] ↔
      ∀ row ∈ rows, query.filter.all (fun condition => truthy (condition.eval context row)) = false := by
    rw [List.eq_nil_iff_forall_not_mem]
    exact ⟨fun absent row inRows => by
        simpa [mem_filtered, inRows] using absent row,
      fun every row member => by
        have := (mem_filtered context query rows row).mp member
        simp [every row this.1] at this⟩
  rw [← noneKept]
  constructor
  · intro every
    obtain ⟨result, member⟩ := List.exists_mem_of_ne_nil _ (Query.possibleResults_ne_nil context query rows)
    exact (kept result member).mp (every result member)
  · exact fun none result member => (kept result member).mpr none

end Belay.Sqlite.Model.Resolved
