import Belay.Sqlite.Programs.Automation.SqlSelect
import Belay.Sqlite.Programs.Claims.PermittedReadRule
import Belay.Sqlite.Programs.Claims.RowsReadRule

set_option doc.verso true

/-! The read of a ready query in {lit}`sql_run` (ADR 0035, D9): the rule
{lit}`Sql.check_query_meaning` replaces the check of the query with a goal over the meaning of the
query, for a listed output and for a permitted output ({lit}`Output.permitted`) alike. Evaluation
closes the premises of the rule, so the rule applies to a query at a concrete context, for
example a read after a permitted read; the program then continues inside that goal, with the facts
of the meaning as hypotheses that the rules of {lit}`sql_select` read. -/

namespace Belay.Sqlite.Run
open Lean Meta Elab Tactic

/-- The premises of {name}`Sql.check_query_meaning` that evaluation or the hints close: the
resolution, the clock value, the known counters, no expression subqueries at the root, the cover
of the meaning, the readiness and the source rows. -/
def meaningPremises : List Name := [`resolved, `clocked, `known, `clean, `covered, `ready, `found]

/-- The names of the hypotheses that the last premise of {name}`Sql.check_query_meaning`
introduces: the result of the meaning, the fact of the meaning, the list of rows, the fact that
the result permits the list, the output of the step, and the fact that the output shows the
canonical form of the result. -/
def meaningNames : List Name := [`meant, `meaning, `rows, `arranged, `chosen, `shows]

/-- Apply {name}`Sql.check_query_meaning` to the check of a query of one SELECT statement with
its values, and close each premise in {name}`meaningPremises` with the procedure of
{lit}`sql_select` ({name}`Select.closeSide`), after the projections of the context are reduced,
so that a premise at the context after an earlier read has no free variable. The result is the
goal for each permitted ranked result, each arrangement and each output that shows its
canonical form. A post that reads the trace can use that last hypothesis. The hypotheses are
introduced ({name}`meaningNames`), and the next context unfolded
({name}`ExecutionContext.next`) in the goal and in each hypothesis: its clock, index and
connection do not depend on the output, so evaluation can read them in the facts of the meaning
and in the later steps. When a premise stays open, for example because the
query is not ready or the database is not concrete, the result is
{lean}`(none : Option MVarId)` and the state is as before. -/
def meaningRead? (hints : Select.Hints) (goal : MVarId) (statement values : Term) :
    TacticM (Option MVarId) := do
  let saved ← Tactic.saveState
  try
    setGoals [goal]
    evalTactic (← `(tactic| refine' Sql.check_query_meaning (statement := $statement)
      (values := $values) rfl rfl ?resolved ?clocked ?known ?clean ?covered ?ready ?found ?reached))
    let goals ← getGoals
    let mut last : Option MVarId := none
    for premise in goals do
      let tag := (← premise.getTag).eraseMacroScopes
      if tag == `reached then
        last := some premise
      else if meaningPremises.contains tag then
        setGoals [premise]
        evalTactic (← `(tactic| try dsimp only))
        let reduced ← getMainGoal
        unless ← Select.closeSide hints reduced do throwError "open premise"
    let some reached := last | throwError "no last premise"
    for other in goals do
      unless other == reached || (← other.isAssigned) do throwError "open argument"
    let (_, entered) ← reached.introN meaningNames.length meaningNames
    setGoals [entered]
    evalTactic (← `(tactic| try dsimp only [ExecutionContext.next] at *))
    return some (← getMainGoal)
  catch _ =>
    saved.restore
    return none

/-- Apply {name}`Sql.check_query_of_rows` to the check of a query of one SELECT statement with its
values, when evaluation gives the output of the step as {name}`Output.rows` of one result: after
the projections of the context are reduced, the kernel computes the output
({name}`Select.closeByEvaluation`). Only evaluation is tried: the elaborator cannot unfold the
step of another output, such as {lit}`Output.oneOf`, within its depth limit. The
result is the goal of the post for the rows of the result, with the next context unfolded
({name}`ExecutionContext.next`), so that the program continues at a concrete context. For example,
a read that follows a permitted read in a program continues here. When evaluation does not give
rows, the result is {lean}`(none : Option MVarId)` and the state is as before. -/
def rowsRead? (goal : MVarId) (statement values : Term) :
    TacticM (Option MVarId) := do
  let saved ← Tactic.saveState
  try
    -- An argument of the rule takes the tag of the goal, which can be the name of a premise.
    goal.setTag .anonymous
    setGoals [goal]
    evalTactic (← `(tactic| refine' Sql.check_query_of_rows (statement := $statement)
      (values := $values) rfl rfl ?output ?reached))
    let goals ← getGoals
    let tagged (name : Name) (premise : MVarId) : TacticM Bool :=
      return (← premise.getTag).eraseMacroScopes == name
    let some output ← goals.findM? (tagged `output) | throwError "no output premise"
    let some reached ← goals.findM? (tagged `reached) | throwError "no last premise"
    setGoals [output]
    evalTactic (← `(tactic| try dsimp only))
    unless ← Select.closeByEvaluation (← getMainGoal) do throwError "open premise"
    for other in goals do
      unless other == reached || (← other.isAssigned) do throwError "open argument"
    setGoals [reached]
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
