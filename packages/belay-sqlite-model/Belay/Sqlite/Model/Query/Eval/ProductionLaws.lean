module

public import Belay.Sqlite.Model.Query.Eval.Production
public import Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionScalarLaws
import all Belay.Sqlite.Model.Query.Eval.Production

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- For every context, query, input and output list, the output belongs to
{name}`Query.visibleOrders` exactly when it is an arrangement of a ranking in
{name}`Query.possibleResults`. Proof sketch: each sample reconstructs
its own bag, so permuting its rows gives every arrangement of the rank. -/
theorem Query.mem_visibleOrders (context : EvalContext) (query : Query)
    (rows output : List (List Value)) :
    output ∈ query.visibleOrders context rows ↔
      ∃ rank ∈ query.possibleResults context rows, rank.arrange output := by
  simp only [visibleOrders, List.mem_eraseDups, List.mem_cons, List.mem_flatMap, mem_groupOrders,
    List.map_map, Function.comp_def, Bag.ofList_sample]
  simp only [show (fun x : Bag (List Value) => x) = id from rfl, List.map_id]
  exact or_iff_right_of_imp (fun eq => eq.symm ▸ query.exists_arrange_results context rows)

/-- For every context, query, input and output list, membership in
{name}`Query.visibleOrders` is equivalent to the existence of a permutation of
{name}`Query.uniqueRecords` sorted by {name}`Query.recordOrder` whose window
({name}`slice` with the query offset and limit), projected with {name}`Prod.fst`,
is the output. The records already account for DISTINCT.
Proof sketch: use the arrangement equivalence, then the window law.
The sort keys remain available until the slice is selected. -/
theorem Query.visibleOrders_iff (context : EvalContext) (query : Query)
    (rows output : List (List Value)) :
    output ∈ query.visibleOrders context rows ↔
      ∃ sorted : List Record, sorted.Perm (query.uniqueRecords context rows) ∧
        sorted.Pairwise (fun a b => query.recordOrder a b = true) ∧
        output = (slice query.offset query.limit sorted).map Prod.fst := by
  rw [mem_visibleOrders, exists_arrange_possibleResults_iff]

/-- For every context, query and input, {name}`Query.results` belongs
to {name}`Query.visibleOrders`. Proof sketch: specialize the ranking witness for the sample. -/
theorem Query.sample_mem_visibleOrders (context : EvalContext) (query : Query)
    (rows : List (List Value)) :
    query.results context rows ∈ query.visibleOrders context rows :=
  (mem_visibleOrders ..).mpr (exists_arrange_results ..)

/-- For every type with decidable equality, candidate and list,
{name}`preferOrder` preserves membership of each value. Proof sketch:
only the candidate can disappear on erasure, and it becomes the head. -/
theorem mem_preferOrder {α : Type} [DecidableEq α] (sample : α) (orders : List α) (x : α) :
    x ∈ preferOrder sample orders ↔ x ∈ orders := by
  unfold preferOrder
  split
  · rename_i member
    by_cases same : x = sample
    · simp [same, member]
    · simp [same, List.mem_erase_of_ne same]
  · rfl

end Belay.Sqlite.Model.Resolved
