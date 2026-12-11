module

public import Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Bag

public section

set_option doc.verso true

/-! Bag append ({lit}`UNION ALL`) and its commutativity and associativity prerequisites used by
quotient lifts in executable bag definitions. -/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β γ : Type}

/-- The rows of both bags, with their duplicates: UNION ALL. -/
def append : Bag α → Bag α → Bag α :=
  Quotient.lift₂ (fun l m => ofList (l ++ m)) fun _ _ _ _ p q => Quotient.sound (p.append q)

/-- {lit}`b ++ c` is UNION ALL of the bags {lit}`b` and {lit}`c`. -/
instance : Append (Bag α) := ⟨append⟩

/-- For all bags {lit}`b` and {lit}`c`: UNION ALL is commutative, {lit}`b ++ c = c ++ b`.
Proof sketch: on the bags of two lists: {lit}`l ++ m` is a permutation of {lit}`m ++ l`. -/
theorem append_comm (b c : Bag α) : b ++ c = c ++ b := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => exact ofList_eq_iff.mpr List.perm_append_comm

/-- For all bags {lit}`b`, {lit}`c` and {lit}`d`: UNION ALL is associative.
Proof sketch: on the bags of three lists, the law of lists {name}`List.append_assoc`. -/
theorem append_assoc (b c d : Bag α) : b ++ c ++ d = b ++ (c ++ d) := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => induction d using induction_on with
      | of_list n => exact congrArg ofList (List.append_assoc l m n)

end Bag

end Belay.Sqlite.Model.Bags
