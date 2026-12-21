module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.DistinctLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution

public section

set_option doc.verso true

/-! Describe compound operators on bags so parent queries can forget child row order. -/

namespace Belay.Sqlite.Model

open Bags Resolved

/-- Whether a bag contains a row that passes the test. Permuting a list preserves the test. -/
def Bags.Bag.any (test : α → Bool) : Bag α → Bool :=
  Quotient.lift (fun rows => rows.any test) fun _ _ h => List.Perm.any_eq h

/-- The permitted result bags of one compound operator under its column collations.
UNION ALL keeps all copies. UNION chooses one member of each class from both inputs.
INTERSECT and EXCEPT choose from the left input and test membership in the right input. -/
def CompoundOperator.meaning (op : CompoundOperator) (cols : List Collation)
    (left right : Bag (List Value)) : ND (Bag (List Value)) :=
  match op with
  | .unionAll => pure (left ++ right)
  | .union => (left ++ right).distinct (sameOutput cols)
  | .intersect => Bag.filter (fun row => right.any (sameOutput cols row)) <$>
      left.distinct (sameOutput cols)
  | .except => Bag.filter (fun row => !right.any (sameOutput cols row)) <$>
      left.distinct (sameOutput cols)

/-- The input-order choice is valid for any operands and operator. Each default omits the
arrangement, so the permutation test has no supplied rows to check. -/
@[simp] theorem CompoundOperator.validChoice_sample (op : CompoundOperator)
    (left right : List (List Value)) : op.validChoice left right (OperatorChoice.sample op) =
      true := by cases op <;> rfl

/-! Relate each permitted bag to a representative choice in the executable operator. -/

/-- A valid optional permutation gives the same input bag. The missing choice
returns the input itself. Proof sketch: split on the option and use permutation equality. -/
private theorem arrange_choice {α : Type} [DecidableEq α] (rows : List α)
    (choice : Option (List α)) (ok : choice.all (fun l => decide (l.Perm rows)) = true) :
    (Bag.ofList rows).arrange (choice.getD rows) := by
  rw [Bag.arrange_ofList_iff]
  cases choice with
  | none => exact .refl _
  | some l => exact of_decide_eq_true ok

/-- For every operator and input lists, each valid choice produces a permitted result bag.
Proof sketch: supply the chosen input order to bag DISTINCT. A right membership test on a
list computes the same Boolean as the test on its bag. -/
theorem CompoundOperator.meaning_of_validChoice (op : CompoundOperator) (cols : List Collation)
    (left right : List (List Value)) (choice : OperatorChoice op)
    (valid : op.validChoice left right choice = true) :
    op.meaning cols (Bag.ofList left) (Bag.ofList right)
      (Bag.ofList (op.combine cols left right choice)) := by
  cases op with
  | unionAll => rw [meaning, ND.pure_apply, Bag.ofList_append]; rfl
  | union =>
    rw [meaning, Bag.ofList_append, Bag.distinct_iff]
    simp only [Bag.firstOfEach_eq]
    exact ⟨_, Bag.ofList_eq_iff.mpr (Bag.arrange_ofList_iff.mp (arrange_choice (left ++ right) choice valid)), rfl⟩
  | intersect | except =>
    simp only [meaning, ND.map_apply, Bag.distinct_iff, Bag.firstOfEach_eq]
    refine ⟨_, ⟨_, Bag.ofList_eq_iff.mpr (Bag.arrange_ofList_iff.mp (arrange_choice left choice valid)), rfl⟩, ?_⟩
    rw [Bag.filter_ofList]
    rfl

/-- For any lists representing the two input bags, each permitted output bag has a valid
choice that produces it. Proof sketch: extract the arrangement from bag DISTINCT and supply
it as the choice. UNION ALL uses unit. -/
theorem CompoundOperator.exists_choice_of_meaning (op : CompoundOperator) (cols : List Collation)
    (left right : List (List Value)) (out : Bag (List Value))
    (allowed : op.meaning cols (Bag.ofList left) (Bag.ofList right) out) :
    ∃ choice : OperatorChoice op, op.validChoice left right choice = true ∧
      Bag.ofList (op.combine cols left right choice) = out := by
  cases op with
  | unionAll =>
    rw [meaning, ND.pure_apply, Bag.ofList_append] at allowed
    exact ⟨(), rfl, allowed.symm⟩
  | union =>
    simp only [meaning, Bag.ofList_append, Bag.distinct_iff, Bag.firstOfEach_eq] at allowed
    obtain ⟨rows, perm, rfl⟩ := allowed
    exact ⟨some rows, decide_eq_true (Bag.ofList_eq_iff.mp perm), rfl⟩
  | intersect | except =>
    simp only [meaning, ND.map_apply, Bag.distinct_iff, Bag.firstOfEach_eq] at allowed
    obtain ⟨_, ⟨rows, perm, rfl⟩, rfl⟩ := allowed
    rw [Bag.filter_ofList]
    exact ⟨some rows, decide_eq_true (Bag.ofList_eq_iff.mp perm), rfl⟩

/-! Relate a compound chain to a single executable fold on the selected operand lists. -/

namespace Resolved

open Bags

/-- The possible bags after the remaining operators. Each step reads the previous step's
chosen bag. Term data can be indices or individual occurrences' selected results. -/
def compoundFoldMeaning {β : Type} (cols : List Collation) (read : β → Bag (List Value)) :
    List (CompoundOperator × β) → Bag (List Value) → ND (Bag (List Value))
  | [], left => pure left
  | (op, term) :: rest, left =>
    op.meaning cols left (read term) >>= compoundFoldMeaning cols read rest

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

end Resolved

end Belay.Sqlite.Model
