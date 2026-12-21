module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
public import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CanonicalLaws
import Belay.Sqlite.Model.Bags.Exec -- shake: keep (ADR 0036 D4)
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.State.Output

public section

set_option doc.verso true

/-! These laws characterize outputs built from lists of ranked query results. -/

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

/-- For every list of results, some list {lit}`listed` has these two properties:

* its members are exactly the canonical forms of the results of the list
  ({name}`Bags.Ranked.canon`);
* {name}`Output.ofResults` gives {name}`Output.rows` of its result when it has one result,
  {name}`Output.oneOf` of it when it has two or more, and {name}`Output.unmodeled` when it has
  none.

The formula does not say that {lit}`listed` is sorted or has each result once. The witness is
{name}`Output.listedResults`, which removes repeats and sorts the results. Proof sketch: sorting
and removing repeats keep the members ({name}`Bags.stableSort_perm`, {name}`List.mem_eraseDups`). -/
theorem Output.ofResults_listed (rs : List (Bags.Ranked (List Value))) :
    ∃ listed : List (Bags.Ranked (List Value)), (∀ x, x ∈ listed ↔ ∃ result ∈ rs, result.canon = x) ∧
      Output.ofResults rs = match listed with
        | [result] => .rows result
        | [] => .unmodeled "the model gives no result for this query"
        | first :: second :: rest => .oneOf (first :: second :: rest) := by
  refine ⟨Output.listedResults rs, fun x => ?_, rfl⟩
  rw [Output.listedResults, (Bags.stableSort_perm _ _).mem_iff, List.mem_eraseDups, List.mem_map]

/-- For every list of results, {name}`Output.ofResults` of it is no error ({name}`Output.isError`
is false). Proof sketch: it is rows, a choice of results, or unmodeled. -/
theorem Output.isError_ofResults (rs : List (Bags.Ranked (List Value))) : (Output.ofResults rs).isError = false := by
  obtain ⟨listed, mem, eq⟩ := Output.ofResults_listed rs
  rw [eq]
  match listed with
  | [] => simp [Output.isError]
  | [result] => simp [Output.isError]
  | first :: second :: rest => simp [Output.isError]

/-- For every result {lit}`result`, the results that {name}`Output.ofResults` lists for the list of
it alone ({name}`Output.listedResults`) are its canonical form ({name}`Bags.Ranked.canon`) alone.
Proof sketch: sorting preserves the singleton by permutation. -/
@[simp] theorem Output.listedResults_singleton (result : Bags.Ranked (List Value)) :
    Output.listedResults [result] = [result.canon] := by
  unfold Output.listedResults
  apply List.perm_singleton.mp
  exact Bags.stableSort_perm _ [result.canon]

/-- For every result {lit}`result`, {name}`Output.ofResults` of the list of it alone is
{name}`Output.rows` of its canonical form ({name}`Bags.Ranked.canon`). Proof sketch: the list of
one result, sorted and without repeats, is the list of its canonical form. -/
theorem Output.ofResults_singleton (result : Bags.Ranked (List Value)) :
    Output.ofResults [result] = .rows result.canon := by
  simp [Output.ofResults]

/-- For every list of rows, the bag of the rows ({name}`Output.bag`) has a row
({name}`Output.hasRows`) exactly when the list is not empty. Proof sketch: the canonical form
keeps the rows ({name}`Bags.Ranked.toBag_canon`). -/
@[simp] theorem Output.hasRows_bag (rows : List (List Value)) :
    (Output.bag rows).hasRows permits = !rows.isEmpty := by
  simp [Output.bag, Output.hasRows, Output.returnsResult, Bags.Ranked.toBag_canon]
  rw [Bags.Ranked.toBag_oneGroup, Bags.Bag.card_ofList]
  cases rows <;> rfl

/-- For every list of rows, the bag of the rows ({name}`Output.bag`) has no row
({name}`Output.hasNoRows`) exactly when the list is empty. Proof sketch: as
{name}`Output.hasRows_bag`. -/
@[simp] theorem Output.hasNoRows_bag (rows : List (List Value)) :
    (Output.bag rows).hasNoRows permits = rows.isEmpty := by
  simp [Output.bag, Output.hasNoRows, Output.returnsResult, Bags.Ranked.toBag_canon]
  rw [Bags.Ranked.toBag_oneGroup, Bags.Bag.card_ofList]
  cases rows <;> rfl

/-- For every two lists of rows, their bags ({name}`Output.bag`) are equal exactly when one list
is a permutation of the other. Proof sketch: equal canonical forms have equal bags of rows
({name}`Bags.Ranked.toBag_canon`), and the bags of two lists are equal exactly when the lists are
permutations ({name}`Bags.Bag.ofList_eq_iff`). -/
theorem Output.bag_eq_iff_perm (first second : List (List Value)) :
    Output.bag first = Output.bag second ↔ first.Perm second := by
  constructor
  · intro same
    injection same with canonical
    have rows := congrArg Bags.Ranked.toBag canonical
    rw [Bags.Ranked.toBag_canon, Bags.Ranked.toBag_canon] at rows
    rw [Bags.Ranked.toBag_oneGroup, Bags.Ranked.toBag_oneGroup] at rows
    exact Bags.Bag.ofList_eq_iff.mp rows
  · intro perm
    unfold Output.bag
    rw [Bags.Bag.ofList_eq_iff.mpr perm]

/-- For every ranked result: it permits the list of its rows in the order of its sample
({name}`sampleRows`, {name}`Bags.Ranked.arrange`). So a claim about each list that a result
permits holds for the rows that the model gives to a program. Proof sketch:
{name}`Bags.Ranked.arrange_flatMap_sample`. -/
theorem arrange_sampleRows (result : Bags.Ranked (List Value)) : result.arrange (sampleRows result) :=
  Bags.Ranked.arrange_flatMap_sample _ result

end Belay.Sqlite.Model
