import Belay.Sqlite.Programs.Automation.SqlSelect
import Belay.Sqlite.Programs.Claims.PermittedReadRule

set_option doc.verso true

/-! The read of a query whose step gives a permitted result ({lit}`Output.permitted`, ADR 0035
D9 (p2)) in {lit}`sql_run`: the rule {lit}`Sql.check_query_permitted` replaces the check of the
query with a goal over the meaning of the query. Evaluation closes the premises of the rule, so
the rule applies to a query on a concrete database; the program then continues inside that
goal, with the facts of the meaning as hypotheses that the rules of {lit}`sql_select` read. -/

namespace Belay.Sqlite.Run
open Lean Meta Elab Tactic

/-- The premises of {name}`Sql.check_query_permitted` that evaluation or the hints close: the
output of the step is permitted, the resolution, the clock value, no subquery source, and the
source rows. -/
def permittedPremises : List Name := [`permitted, `resolved, `clocked, `plain, `found]

/-- The names of the hypotheses that the last premise of {name}`Sql.check_query_permitted`
introduces: the result of the meaning, the fact of the meaning, the list of rows, the fact that
the result permits the list, and the output of the step. -/
def permittedNames : List Name := [`meant, `meaning, `rows, `arranged, `chosen]

/-- Apply {name}`Sql.check_query_permitted` to the check of a query of one SELECT statement with
its values, and close each premise in {name}`permittedPremises` with the procedure of
{lit}`sql_select` ({name}`Select.closeSide`). The result is the goal of the last premise with its
hypotheses introduced ({name}`permittedNames`), and the next context unfolded
({name}`ExecutionContext.next`): its clock, index and connection do not depend on the output, so
evaluation can read them in the later steps. When a premise stays open, for example because
the output of the step is not permitted or the database is not concrete, the result is
{lean}`(none : Option MVarId)` and the state is as before. -/
def permittedRead? (hints : Select.Hints) (goal : MVarId) (statement values : Term) :
    TacticM (Option MVarId) := do
  let saved ← Tactic.saveState
  try
    setGoals [goal]
    evalTactic (← `(tactic| refine' Sql.check_query_permitted (statement := $statement)
      (values := $values) rfl rfl ?permitted ?resolved ?clocked ?plain ?found ?reached))
    let goals ← getGoals
    let mut last : Option MVarId := none
    for premise in goals do
      let tag := (← premise.getTag).eraseMacroScopes
      if tag == `reached then
        last := some premise
      else if permittedPremises.contains tag then
        unless ← Select.closeSide hints premise do throwError "open premise"
    let some reached := last | throwError "no last premise"
    for other in goals do
      unless other == reached || (← other.isAssigned) do throwError "open argument"
    let (_, entered) ← reached.introN permittedNames.length permittedNames
    setGoals [entered]
    evalTactic (← `(tactic| try dsimp only [ExecutionContext.next]))
    return some (← getMainGoal)
  catch _ =>
    saved.restore
    return none

/-- Close the premise {lit}`modeled` of a read rule by evaluation: the step continues
({name}`Model.RunStep.continues_iff`), and {name}`Select.closeSide` decides it when it has no free
variable after the projections of the context are reduced. After a permitted read, the context of
a later read is concrete, but the procedure of {lit}`sql_select` does not prove the check of the
later read when its post reads the result of the permitted read. The result tells whether the
premise is closed; when it is not, the state is as before. -/
def closesModeledByEvaluation (hints : Select.Hints) (tag : Name) (goal : MVarId) :
    TacticM Bool := do
  unless tag == `modeled do return false
  let saved ← Tactic.saveState
  try
    setGoals [goal]
    evalTactic (← `(tactic| refine Model.RunStep.continues_iff.mp ?_))
    evalTactic (← `(tactic| try dsimp only))
    let step ← getMainGoal
    if !(← instantiateMVars (← step.getType)).hasFVar then
      if ← Select.closeSide hints step then return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

end Belay.Sqlite.Run
