module

public import Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun

public section

set_option doc.verso true

/-! Structural laws for binding parameter-value lists to statements in a script. -/

namespace Belay.Sqlite.Model

/-- For every statement, rest of the script, list of values and rest of the lists,
{name}`bindValues` of the script and the lists is the pair of the first statement and the first
list, followed by {name}`bindValues` of the rest of the script and the rest of the lists. Proof
sketch: the definition. -/
@[simp] theorem bindValues_cons_cons {α : Type} (statement : α) (rest : List α) (values : List Value)
    (later : List (List Value)) :
    bindValues (statement :: rest) (values :: later) = (statement, values) :: bindValues rest later := by rfl

/-- For every script and list of lists of values, the statements of {name}`bindValues` are the
script. Proof sketch: induction on the script. -/
@[simp] theorem map_fst_bindValues {α : Type} (script : List α) (values : List (List Value)) :
    (bindValues script values).map (·.1) = script := by
  induction script generalizing values with
  | nil => rfl
  | cons statement rest ih => simp [bindValues, ih]

end Belay.Sqlite.Model
