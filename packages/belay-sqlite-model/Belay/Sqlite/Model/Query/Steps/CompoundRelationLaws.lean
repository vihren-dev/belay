module

import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices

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

end Belay.Sqlite.Model
