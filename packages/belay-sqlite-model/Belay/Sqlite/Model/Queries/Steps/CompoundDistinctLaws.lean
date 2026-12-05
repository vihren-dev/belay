import Belay.Sqlite.Model.Queries.Steps.CompoundRelation

set_option doc.verso true

/-! Relate each permitted bag to a representative choice in the executable operator. -/

namespace Belay.Sqlite.Model

open Bags Resolved

/-- A valid optional permutation gives an arrangement of the input bag. The missing choice
returns the input itself. Proof sketch: split on the option and use permutation equality. -/
private theorem arrange_choice {α : Type} [DecidableEq α] (rows : List α)
    (choice : Option (List α)) (ok : choice.all (fun l => decide (l.Perm rows)) = true) :
    (Bag.ofList rows).arrange (choice.getD rows) := by
  cases choice with
  | none => rfl
  | some l => exact Bag.ofList_eq_iff.mpr (of_decide_eq_true ok)

/-- For every operator and input lists, each valid choice produces a permitted result bag.
Proof sketch: supply the chosen input order to bag DISTINCT. A right membership test on a
list computes the same Boolean as the test on its bag. -/
theorem CompoundOperator.meaning_of_validChoice (op : CompoundOperator) (cols : List Collation)
    (left right : List (List Value)) (choice : OperatorChoice op)
    (valid : op.validChoice left right choice = true) :
    op.meaning cols (Bag.ofList left) (Bag.ofList right)
      (Bag.ofList (op.combine cols left right choice)) := by
  cases op with
  | unionAll => rfl
  | union => exact ⟨_, arrange_choice (left ++ right) choice valid, rfl⟩
  | intersect | except =>
    exact ⟨_, ⟨_, arrange_choice left choice valid, rfl⟩, rfl⟩

/-- For any lists representing the two input bags, each permitted output bag has a valid
choice that produces it. Proof sketch: extract the arrangement from bag DISTINCT and supply
it as the choice. UNION ALL uses unit. -/
theorem CompoundOperator.exists_choice_of_meaning (op : CompoundOperator) (cols : List Collation)
    (left right : List (List Value)) (out : Bag (List Value))
    (allowed : op.meaning cols (Bag.ofList left) (Bag.ofList right) out) :
    ∃ choice : OperatorChoice op, op.validChoice left right choice = true ∧
      Bag.ofList (op.combine cols left right choice) = out := by
  cases op with
  | unionAll => exact ⟨(), rfl, allowed.symm⟩
  | union =>
    obtain ⟨rows, perm, rfl⟩ := allowed
    exact ⟨some rows, decide_eq_true (Bag.ofList_eq_iff.mp perm), rfl⟩
  | intersect | except =>
    obtain ⟨_, ⟨rows, perm, rfl⟩, rfl⟩ := allowed
    exact ⟨some rows, decide_eq_true (Bag.ofList_eq_iff.mp perm), rfl⟩

end Belay.Sqlite.Model
