module

public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Assign representative choices to the operators that remove duplicate rows. -/

namespace Belay.Sqlite.Model.Resolved

/-- The representative choice for one operator. UNION ALL takes unit. Each other operator takes
an optional arrangement of the rows it deduplicates. Use none for the input order. -/
@[expose] def OperatorChoice : CompoundOperator → Type
  | .unionAll => Unit
  | .union | .intersect | .except => Option (List (List Value))

/-- The input-order choice for every operator. -/
def OperatorChoice.sample : (op : CompoundOperator) → OperatorChoice op
  | .unionAll => ()
  | .union | .intersect | .except => none

/-- The operator spine of a compound, independent of the data attached to each term.
Structural recursion exposes the head operator when compiling dependent choices. -/
-- Lean must reduce the choice index when compiling CompoundChoices.foldl across modules.
@[expose] def compoundOperators {β : Type} : List (CompoundOperator × β) → List CompoundOperator
  | [] => []
  | (op, _) :: rest => op :: compoundOperators rest

/-- Choices in term order. Each position carries only the type of choice its operator reads. -/
@[expose] def CompoundChoices : List CompoundOperator → Type
  | [] => Unit
  | op :: rest => OperatorChoice op × CompoundChoices rest

/-- Select the input order at each compound operator. -/
def CompoundChoices.sample : (terms : List CompoundOperator) → CompoundChoices terms
  | [] => ()
  | op :: rest => (OperatorChoice.sample op, sample rest)

end Belay.Sqlite.Model.Resolved

namespace Belay.Sqlite.Model

open Resolved

/-- Whether the supplied choice preserves the input to DISTINCT with all its multiplicities.
UNION reads both operands. INTERSECT and EXCEPT read the left. UNION ALL has no choice. -/
def CompoundOperator.validChoice (op : CompoundOperator) (left right : List (List Value))
    (choice : OperatorChoice op) : Bool :=
  match op, choice with
  | .unionAll, _ => true
  | .union, rows => rows.all fun l => decide (l.Perm (left ++ right))
  | .intersect, rows | .except, rows => rows.all fun l => decide (l.Perm left)

end Belay.Sqlite.Model
