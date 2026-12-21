module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Catalog.TableChangesLaws
import Belay.Sqlite.Model.Execution.StepRuleAttr
import Belay.Sqlite.Model.Resolution.Write.StatementExpressionsLaws
import Belay.Sqlite.Model.Values.Core.CountersLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.PossibleOutput
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementOutput
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlCounted
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementClock
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The exact kind rule of CREATE TABLE. The rule {lit}`runScriptStep_createTable_eq` applies to a statement that
resolves to {lit}`Resolved.Statement.createTable`. A case split on the condition of its equation gives each fact
about the step: the output, the next connection and the absence of a further execution. A CREATE
TABLE text can also resolve to a prepare error (a name in use) or to a no-op ({lit}`IF NOT EXISTS`). The resolved constructor selects the rule in each case. -/

namespace Belay.Sqlite.Model

/-- The kind rule of CREATE TABLE. For every resolution context, clock, index, connection, statement, parameter
values, resolution state, target position, name and table definition: if the statement resolves from the
connection to CREATE TABLE of the table with the name at the target position, the step of the statement is
exactly this:
* When the target position is the length of the catalog of the database and the database has one row list for
  each catalog object, the step continues with output {lean}`Output.done 0`, with the connection whose database
  is the database after CREATE TABLE ({name}`Database.createTable`) and with nothing else changed
  ({name}`Connection.withDatabase`), and with no further execution.
* Otherwise the run ends with the reason {name}`unmodeledHere`.
The rule has no premise about the clock, the counters or the settings: CREATE TABLE reads neither the clock nor a
counter, counts nothing, and keeps the settings. A valid database satisfies the second condition, and the resolver
gives the end of the catalog as the target. Proof sketch: unfold the step with the resolution; the effect is
{name}`step` of CREATE TABLE, which succeeds exactly under the two conditions and else fails as unmodeled; the
counts are the default ({name}`Counters.apply_default`), and the resolution certificate keeps the settings. -/
@[step_rule] theorem runScriptStep_createTable_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {name : Identifier} {table : CatalogTable}
    (found : resolveStatement context connection.resolveState statement = .ok (.createTable target name table, after)) :
    runScriptStep context clock index connection statement parameters =
      if target = connection.state.database.catalog.length ∧
          connection.state.database.rows.length = connection.state.database.catalog.length then
        .continued (.done 0) (connection.withDatabase (connection.state.database.createTable name table)) []
      else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.createTable target name table).isControl = false := by
    rw [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  have reads : (Resolved.Statement.createTable target name table).clockExpressions = [] :=
    Resolved.Statement.clockExpressions_createTable _ _ _
  have quiet : (Resolved.Statement.createTable target name table).readsClock = false := by
    simp [Resolved.Statement.readsClock, reads]
  have noCounters : (Resolved.Statement.createTable target name table).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [reads]
  simp only [runScriptStep, runScriptStepWith, found, ranScriptStep, statementClock, quiet,
    noCounters,
    advanceRun_ordinary index _ connection.state _ ordinary, SqlState.statementRun, runStatement, Model.step]
  by_cases guard : target = connection.state.database.catalog.length ∧
      connection.state.database.rows.length = connection.state.database.catalog.length
  · simp only [Bool.false_eq_true, ite_true, ite_false, Counters.firstUnknown_nil, Option.isNone_none, Bool.and_self,
    Bool.not_true, Output.ofStep, haltError, SqlTransition.counted, SqlState.publish, guard, BEq.rfl,
    Counters.apply_default, statementOutput, Resolved.Statement.returnsRows, Option.getD_none, RunStep.withOthers,
    StatementExecution.ofAlternatives, same, Connection.resolveState, List.mapM_nil, Connection.afterStep,
    Connection.withDatabase, Database.createTable_eq]
    rfl
  · simp only [Bool.false_eq_true, ite_false, Counters.firstUnknown_nil, Option.isNone_none, Bool.and_self,
    Bool.not_true, Output.ofStep, SqlTransition.counted, SqlState.publish, Bool.and_eq_true, beq_iff_eq, guard,
    reduceCtorEq, haltError_failed]

end Belay.Sqlite.Model
