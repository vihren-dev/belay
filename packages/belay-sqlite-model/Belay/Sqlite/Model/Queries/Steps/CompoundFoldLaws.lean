import Belay.Sqlite.Model.Queries.Steps.CompoundDistinctLaws

set_option doc.verso true

/-! Relate a compound chain to a single executable fold on the selected operand lists. -/

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- The possible bags after the remaining operators. Each step reads the previous step's
chosen bag. Term data can be indices or individual occurrences' selected results. -/
def compoundFoldMeaning {β : Type} (cols : List Collation) (read : β → Bag (List Value)) :
    List (CompoundOperator × β) → Bag (List Value) → ND (Bag (List Value))
  | [], left => pure left
  | (op, term) :: rest, left =>
    op.meaning cols left (read term) >>= compoundFoldMeaning cols read rest

/-- For any terms, starting rows and choices, the rows from {name}`combinedRows` are independent
of both the accumulated Boolean and its test. Proof sketch: each step updates the same rows,
then apply induction with the new flags. -/
theorem combinedRows_rows_eq {β : Type} (cols : List Collation) (read : β → List (List Value))
    (test test' : (op : CompoundOperator) → List (List Value) → List (List Value) →
      OperatorChoice op → Bool) (terms : List (CompoundOperator × β))
    (choices : CompoundChoices (compoundOperators terms)) (left : List (List Value))
    (ok ok' : Bool) : (combinedRows cols read test terms choices (left, ok)).1 =
      (combinedRows cols read test' terms choices (left, ok')).1 := by
  induction terms generalizing left ok ok' with
  | nil => rfl
  | cons pair rest ih => exact ih choices.2 _ _ _

/-- A fold with a false incoming flag cannot finish with a true flag. Proof sketch: each step
takes the conjunction with the previous flag. -/
private theorem combinedRows_false {β : Type} (cols : List Collation)
    (read : β → List (List Value))
    (test : (op : CompoundOperator) → List (List Value) → List (List Value) →
      OperatorChoice op → Bool) (terms : List (CompoundOperator × β))
    (choices : CompoundChoices (compoundOperators terms)) (left : List (List Value)) :
    (combinedRows cols read test terms choices (left, false)).2 =
      false := by
  induction terms generalizing left with
  | nil => rfl
  | cons pair rest ih => exact ih choices.2 _

/-- For any operand lists, the fold permits an output bag exactly when some choice passes all
per-step validity checks and its executable fold produces that bag. Proof sketch: for each
operator use soundness on its valid choice or extract a choice for the permitted intermediate
bag. Apply induction to the tail with the actual intermediate rows. -/
theorem compoundFoldMeaning_iff {β : Type} (cols : List Collation) (read : β → List (List Value))
    (terms : List (CompoundOperator × β)) (left : List (List Value)) (out : Bag (List Value)) :
    compoundFoldMeaning cols (fun t => Bag.ofList (read t)) terms (Bag.ofList left) out ↔
      ∃ c : CompoundChoices (compoundOperators terms),
        let run := combinedRows cols read CompoundOperator.validChoice terms c (left, true)
        run.2 = true ∧ Bag.ofList run.1 = out := by
  induction terms generalizing left with
  | nil => exact ⟨fun h => ⟨(), rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  | cons pair rest ih =>
    obtain ⟨op, t⟩ := pair
    constructor
    · rintro ⟨mid, step, tail⟩
      obtain ⟨c, valid, rfl⟩ := op.exists_choice_of_meaning _ _ _ _ step
      obtain ⟨cs, hv, rows⟩ := (ih _).mp tail
      exact ⟨(c, cs), by simpa [combinedRows, CompoundChoices.foldl, valid] using And.intro hv rows⟩
    · rintro ⟨⟨c, cs⟩, valid, rows⟩
      cases v : op.validChoice left (read t) c with
      | false =>
        change (combinedRows _ _ _ rest cs
          (_, true && op.validChoice left (read t) c)).2 = true at valid
        rw [v, Bool.true_and, combinedRows_false] at valid
        contradiction
      | true =>
        refine ⟨_, op.meaning_of_validChoice cols left (read t) c v, (ih _).mpr ⟨cs, ?_⟩⟩
        simpa [combinedRows, CompoundChoices.foldl, v] using And.intro valid rows

end Belay.Sqlite.Model.Resolved
