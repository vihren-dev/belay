module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.Claims.OutputResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.State.Output

public section

set_option doc.verso true

/-! What the output of a query says about the results that SQLite may give for it
({name}`Belay.Sqlite.Model.Output.ofResults`): the output has rows exactly when there is at least one
result and each result has a row, has no rows exactly when there is at least one result and no
result has a row, and is never an error (ADR 0017, S4). -/

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

/-- For every list of results {lit}`rs`, list {lit}`listed` whose members are the canonical forms
of the members of {lit}`rs` ({name}`Bags.Ranked.canon`) and property of a result: the claim that
{lit}`rs` has a member and that the canonical form of each member has the property is the claim
that {lit}`listed` has a member and that each member has the property. Proof sketch: the members
correspond, so the two claims are the same. -/
theorem Output.listed_iff (rs listed : List (Bags.Ranked (List Value)))
    (mem : ∀ x, x ∈ listed ↔ ∃ result ∈ rs, result.canon = x) (property : Bags.Ranked (List Value) → Prop) :
    (rs ≠ [] ∧ ∀ result ∈ rs, property result.canon) ↔ (listed ≠ [] ∧ ∀ result ∈ listed, property result) := by
  have same : listed = [] ↔ rs = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, mem, not_exists, not_and]
    exact ⟨fun h r m => h r.canon r m rfl, fun h x r m _ => h r m⟩
  refine and_congr (not_congr same.symm) ⟨fun h r m => ?_, fun h r m => h r.canon ((mem _).2 ⟨r, m, rfl⟩)⟩
  obtain ⟨source, inRs, rfl⟩ := (mem r).1 m
  exact h source inRs

/-- For every list of results {lit}`rs`, {name}`Output.ofResults` of it has rows
({name}`Output.hasRows`) exactly when {lit}`rs` is not empty and each result in it has a row: the
bag of all its rows ({name}`Bags.Ranked.toBag`) is not empty. With no result, the output is
{name}`Output.unmodeled`, which has no rows. Proof sketch: the output lists the canonical forms
of the results ({name}`Output.ofResults_listed`), which have the same rows
({name}`Bags.Ranked.toBag_canon`); one case for each shape of the list. -/
theorem Output.hasRows_ofResults (rs : List (Bags.Ranked (List Value))) :
    (Output.ofResults rs).hasRows permits = true ↔ rs ≠ [] ∧
        ∀ result ∈ rs, result.toBag.card ≠ 0 := by
  obtain ⟨listed, mem, eq⟩ := Output.ofResults_listed rs
  have canonical := Output.listed_iff rs listed mem (·.toBag.card ≠ 0)
  simp only [Bags.Ranked.toBag_canon] at canonical
  rw [eq, canonical]
  match listed with
  | [] => simp [Output.hasRows_iff_returnsResult, Output.returnsResult]
  | [result] => simp [Output.hasRows_iff_returnsResult, Output.returnsResult]
  | first :: second :: rest => simp [Output.hasRows_iff_returnsResult, Output.returnsResult]

/-- For every list of results {lit}`rs`, {name}`Output.ofResults` of it has no rows
({name}`Output.hasNoRows`) exactly when {lit}`rs` is not empty and each result in it has no row:
the bag of all its rows ({name}`Bags.Ranked.toBag`) is empty. Proof sketch: as
{name}`Output.hasRows_ofResults`. -/
theorem Output.hasNoRows_ofResults (rs : List (Bags.Ranked (List Value))) :
    (Output.ofResults rs).hasNoRows permits = true ↔ rs ≠ [] ∧
        ∀ result ∈ rs, result.toBag.card = 0 := by
  obtain ⟨listed, mem, eq⟩ := Output.ofResults_listed rs
  have canonical := Output.listed_iff rs listed mem (·.toBag.card = 0)
  simp only [Bags.Ranked.toBag_canon] at canonical
  rw [eq, canonical]
  match listed with
  | [] => simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult]
  | [result] => simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult]
  | first :: second :: rest => simp [Output.hasNoRows_iff_returnsResult, Output.returnsResult]

/-- For every list of results {lit}`rs` and every property {lit}`Q` of a ranked result:
{name}`Output.ofResults` of {lit}`rs` returns a result with {lit}`Q`
({name}`Output.returnsResult`) exactly when {lit}`rs` is not empty and the canonical form of each
result in it ({name}`Bags.Ranked.canon`) satisfies {lit}`Q`. With no result, the output is
{name}`Output.unmodeled`, which returns nothing. Proof sketch: the output lists the canonical
forms of the results ({name}`Output.ofResults_listed`); one case for each shape of the list. -/
theorem Output.returnsResult_ofResults (rs : List (Bags.Ranked (List Value))) (property : Bags.Ranked (List Value) → Prop) :
    (Output.ofResults rs).returnsResult permits property ↔ rs ≠ [] ∧
        ∀ result ∈ rs, property result.canon := by
  obtain ⟨listed, mem, eq⟩ := Output.ofResults_listed rs
  rw [eq, Output.listed_iff rs listed mem]
  match listed with
  | [] => simp [Output.returnsResult]
  | [result] => simp [Output.returnsResult]
  | first :: second :: rest => simp [Output.returnsResult]

end Belay.Sqlite.Model
