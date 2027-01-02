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

/-- For every context, query, stable input and output order, preferring
one order for sampling preserves the entire membership predicate of
{name}`Query.visibleOrders`. Proof sketch: use {name}`mem_preferOrder`
when a grouping sorter suggests a different sample. -/
theorem Query.mem_preferredOrders (ctx : EvalContext) (q : Query)
    (rows output : List (List Value)) :
    output ∈ q.preferredOrders ctx rows ↔ output ∈ q.visibleOrders ctx rows := by
  simp only [preferredOrders, preferredOrdersUsing]
  split
  · rfl
  · exact mem_preferOrder ..

/-- Check one proposed full order of the records of a bound block. Keep
the hidden sort values until the check is complete. A permutation check
preserves occurrence counts. This check is independent of the listing
budget. The caller supplies stable rows and fixed upstream choices. -/
def Query.validateWindow (ctx : EvalContext) (q : Query) (rows : List (List Value))
    (proposal : List Record) : Option (List (List Value)) :=
  if proposal.Perm (q.uniqueRecords ctx rows) ∧
      proposal.Pairwise (fun a b => q.recordOrder a b = true) then
    some ((slice q.offset q.limit proposal).map Prod.fst)
  else none

/-- For every context, query, input, proposal and output, {name}`Query.validateWindow`
returns the output exactly when the proposal permutes {name}`Query.uniqueRecords`,
is ordered by {name}`Query.recordOrder` and projects to that output after
{name}`slice` with the query offset and limit.
Proof sketch: check the guard and the final projection. -/
theorem Query.validateWindow_iff (ctx : EvalContext) (q : Query) (rows : List (List Value))
    (proposal : List Record) (output : List (List Value)) :
    q.validateWindow ctx rows proposal = some output ↔
      proposal.Perm (q.uniqueRecords ctx rows) ∧
      proposal.Pairwise (fun a b => q.recordOrder a b = true) ∧
      output = (slice q.offset q.limit proposal).map Prod.fst := by
  unfold validateWindow
  split
  · rename_i ok
    rw [Option.some.injEq, eq_comm]
    simp only [ok.1, ok.2, true_and]
  · rename_i invalid
    simp only [reduceCtorEq, false_iff]
    exact fun h => invalid ⟨h.1, h.2.1⟩

/-- For every bound query, context, stable input and output, some order
passes {name}`Query.validateWindow` with that output exactly when the
output arranges a ranking in {name}`Query.possibleResults`. This is a law
for a fixed input to the sort. It assumes full demand and says nothing
about upstream faults. Proof sketch: translate the validation conditions
to the permutation witness, then to an arrangement. -/
theorem Query.validateWindow_complete (ctx : EvalContext) (q : Query)
    (rows output : List (List Value)) :
    (∃ proposal, q.validateWindow ctx rows proposal = some output) ↔
      ∃ rank ∈ q.possibleResults ctx rows, rank.arrange output := by
  rw [← mem_visibleOrders, visibleOrders_iff]
  simp only [validateWindow_iff]

/-- For any context, query, stable source, demand mode and successful sample,
suppose {name}`Query.bindWindow` succeeds with a nonzero limit, the settled
run is fault-free, the block is listable, noncompound and not totally ordered,
and the visible orders fit the budget. For every output, a proposal passes
{name}`Query.validateWindow` on that bound block exactly when the full
{name}`Query.windowProductions` listing contains a successful production of
that output. Proof sketch: select the tie branch of the listing. Preferring
a sample preserves membership, and both sides reduce to the same ranking. -/
theorem Query.windowProductions_iff (ctx : EvalContext) (q bound : Query) (source : SourceRows)
    (streaming : Bool) (sample output : List (List Value))
    (ok : q.productionOver ctx source streaming = some ⟨sample, none⟩)
    (binding : q.bindWindow ctx.parameters = some bound) (nonzero : bound.limit ≠ some 0)
    (safe : (q.settledRun ctx source.rows).fault = .none)
    (simple : q.compound = none) (certain : q.listableOn ctx source.rows = true)
    (ties : q.totallyOrdered ctx source.rows = false)
    (fits : visibleOrdersFit expressionListingBudget bound.offset bound.limit
      (bound.tieGroupRows ctx source.rows) = true) :
    (∃ proposal, bound.validateWindow ctx source.rows proposal = some output) ↔
      ∃ orders, q.windowProductions ctx source streaming = some orders ∧
        (⟨output, none⟩ : SourceProduction) ∈ orders := by
  rw [validateWindow_complete, ← mem_visibleOrders]
  simp [windowProductions, windowProductionsUsing, ok, binding, nonzero, safe, simple, certain, ties, fits, guard, mem_preferredOrders]

end Belay.Sqlite.Model.Resolved
