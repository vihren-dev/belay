import Belay.Sqlite.Model.Shared.Resolved.QueryForm

set_option doc.verso true

/-! Assign representative choices to the operators that remove duplicate rows. -/

namespace Belay.Sqlite.Model.Resolved

/-- The representative choice for one operator. UNION ALL takes unit. Each other operator takes
an optional arrangement of the rows it deduplicates. Use none for the input order. -/
def OperatorChoice : CompoundOperator → Type
  | .unionAll => Unit
  | .union | .intersect | .except => Option (List (List Value))

/-- The input-order choice for every operator. -/
def OperatorChoice.sample : (op : CompoundOperator) → OperatorChoice op
  | .unionAll => ()
  | .union | .intersect | .except => none

/-- Choices in term order. Each position carries only the type of choice its operator reads. -/
def CompoundChoices : List (CompoundOperator × Nat) → Type
  | [] => Unit
  | (op, _) :: rest => OperatorChoice op × CompoundChoices rest

/-- Select the input order at each compound operator. -/
def CompoundChoices.sample : (terms : List (CompoundOperator × Nat)) → CompoundChoices terms
  | [] => ()
  | (op, _) :: rest => (OperatorChoice.sample op, sample rest)

end Belay.Sqlite.Model.Resolved
