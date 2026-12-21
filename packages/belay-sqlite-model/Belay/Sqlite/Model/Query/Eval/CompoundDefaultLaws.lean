module

import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.CompoundRows

public section

set_option doc.verso true

/-! Connect the input-order certificate to ordinary left folds on compound terms. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every step, term list and starting value, folding input-order choices gives the ordinary
left fold of the step with the default at each operator. Proof sketch: each head uses its
default, then apply induction to the tail with the new accumulator. -/
@[simp] theorem CompoundChoices.foldl_sample {α β : Type}
    (step : α → (op : CompoundOperator) → β → OperatorChoice op → α)
    (terms : List (CompoundOperator × β)) (acc : α) :
    foldl step terms (sample (compoundOperators terms)) acc = terms.foldl
      (fun a (op, i) => step a op i (OperatorChoice.sample op)) acc := by
  induction terms generalizing acc with
  | nil => rfl
  | cons pair rest ih => exact ih _

end Belay.Sqlite.Model.Resolved
