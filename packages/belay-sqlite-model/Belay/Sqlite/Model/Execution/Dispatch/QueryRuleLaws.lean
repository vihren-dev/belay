module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.RunMessages
import Belay.Sqlite.Model.Execution.StepRuleAttr
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRunIndexLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.Frame.ReadOnlyFrameLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The exact step of a resolved query and the modeled choices in its output. -/

namespace Belay.Sqlite.Model

/-- For each resolved query, a missing clock or unknown counter ends its step with the
corresponding reason. A query outside the described fragment ends as unmodeled. A missing
source or result also ends the run. A window type mismatch, integer overflow and definite
function fault give their SQLite error codes, in that order. A permitted result
({name}`Resolved.Query.permittedOn`) gives {name}`Output.permitted`. Else, among the distinct,
sorted row results, no result ends the run, one gives rows, and two or more give a choice. A
continuing query keeps the connection and has no further execution. Proof sketch: the general output
equation and the read-only frame determine the whole step. Expand the output on query data. -/
@[step_rule] theorem runScriptStep_query_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {query : Resolved.Query} {subqueries : List Resolved.Query}
    (found : resolveStatement context connection.resolveState statement = .ok (.query query subqueries, after)) :
    runScriptStep context clock index connection statement parameters =
      let resolved := Resolved.Statement.query query subqueries
      let db := connection.state.database
      match statementClock clock index resolved with
      | none => .ended clockUnmodeled
      | some value => match connection.state.counters.firstUnknown resolved.counterReads with
        | some kind => .ended (counterUnknownReason kind)
        | none =>
          let counters := connection.state.counters.view resolved.counterReads
          if query.described value counters parameters db subqueries then
            match query.outputOn value counters parameters db subqueries with
            | .unmodeled reason => .ended reason
            | out => .continued out connection []
          else .ended unmodeledHere := by
  let fromOutput : Output → RunStep
    | .unmodeled reason => .ended reason
    | out@(.rows _) | out@(.oneOf _) | out@(.done _) | out@(.error _) | out@(.permitted _) =>
      .continued out connection []
  have read : runScriptStep context clock index connection statement parameters =
      fromOutput (resolvedStepOutput clock index connection parameters (.query query subqueries)) := by
    have output := runScriptStep_output context clock index connection statement parameters
    simp only [found] at output
    cases step : runScriptStep context clock index connection statement parameters with
    | ended reason => rw [← output, step]; rfl
    | continued out next others =>
      obtain ⟨rfl, rfl⟩ := runScriptStep_readOnly_keeps found (.inl ⟨_, _, rfl⟩) step
      have ongoing := (runScriptStep_continued step).2
      rw [← output, step]
      cases out <;> first | rfl | cases ongoing
  rw [read]
  dsimp only
  cases clocked : statementClock clock index (.query query subqueries) with
  | none => simp [resolvedStepOutput, clocked, fromOutput]
  | some value =>
    cases known : connection.state.counters.firstUnknown
        (Resolved.Statement.query query subqueries).counterReads with
    | some kind => simp [resolvedStepOutput, clocked, known, fromOutput]
    | none =>
      rw [resolvedStepOutput_query_at clock index connection parameters query subqueries clocked known]
      dsimp only
      split
      · cases query.outputOn value _ parameters connection.state.database subqueries <;> rfl
      · rfl

end Belay.Sqlite.Model
