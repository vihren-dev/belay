module

public import Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
public import Belay.Sqlite.Model.Execution.Dispatch.UpsertRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.Dispatch.UpsertRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteRuleProofsLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.KeyRun
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlCounted
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The exact DROP step with the resolved write programs of its implicit deletion. -/

namespace Belay.Sqlite.Model

/-- For any context, clock, index, connection and bound values, suppose resolution gives a DROP
with write rules. A missing required clock or unknown counter ends the run. Unsupported key
or trigger work ends it as unmodeled. A successful drop reports zero changes, installs the
database produced by the programs and applies their counts. An unmodeled effect ends the
step. Each modeled refusal reports its primary code and applies its counts and conflict
algorithm. Each continuing step has one execution. Proof sketch: the support, effect and counts
come from {name}`dropKeys`; a successful DDL output reports zero. -/
@[step_rule] theorem runScriptStep_dropWithRules_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {positions : List Nat} {rules : Resolved.WriteRules}
    (found : resolveStatement context connection.resolveState statement = .ok (.drop positions (some rules), after)) :
    runScriptStep context clock index connection statement parameters =
      let stmt := Resolved.Statement.drop positions (some rules)
      match statementClock clock index stmt with
      | none => .ended clockUnmodeled
      | some value => match connection.state.counters.firstUnknown stmt.counterReads with
        | some kind => .ended (counterUnknownReason kind)
        | none =>
          let result := dropKeys rules value positions connection.state.database
          if result.ready then
            match result.effect with
            | .ok database => .continued (.done 0) (connection.afterWrite database result.counts) []
            | .error (reason, reached) => if reason = .unmodeled then .ended unmodeledHere
              else .continued (.error reason.primaryCode) (connection.afterWriteError index reason reached result.counts) []
          else .ended unmodeledHere := by
  apply runScriptStep_of_single_write found (by rw [Resolved.Statement.isControl_eq])
    (by rw [Resolved.Statement.fromQuery_eq]) (fun _ _ _ => rfl) (fun _ _ _ h => nomatch h)
  intro value
  simp only [runStatement, Option.map_some,
    StatementRun.withKeys, Bool.true_and]
  rfl

end Belay.Sqlite.Model
