module

public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Query.Exec -- shake: keep
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Check one order of a rule-free INSERT SELECT. Only this order needs
to be ready. A transfer that would preserve different rowids leaves a gap. -/
def insertOrderAttempt {α : Type} (frame : Database)
    (finish : Resolved.Statement → StatementRun.Alternative → Except String α)
    (parameters : List Value) (connection : Connection) (clock : Int) (target : Nat) (cells : List Resolved.SourceCell)
    (query : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) (table : Table) (production : Option SourceProduction) :
    Except String α := do
  let some source := production | throw unmodeledHere
  let database := connection.state.database
  let stmt := Resolved.Statement.insertSelect target cells query clauses returning algorithm subqueries none
  let counters := connection.state.counters.view stmt.counterReads
  let context := Resolved.statementContext clock counters parameters frame subqueries
  let plan := recordTransfer target cells query algorithm none database frame table
  let run := insertSelectOutcome clock context database target table (plan.cells cells) clauses algorithm none
    subqueries.isEmpty source
  unless run.ready && plan.isOrdinary && Resolved.subqueriesPlain subqueries &&
      Resolved.cellsReady context [Resolved.fixedCells cells] && (LiteralData.upsertIndexReady database.catalog target table clauses && upsertJsonReady clauses returning) do
    throw unmodeledHere
  finish stmt
    { effect := run.effect, counts := run.counts, keyRows := run.keyRows, images := run.images }

/-- On a statement with incomplete coverage, a missing source or common
precondition gives no witnesses. A failed order still permits inspection of
the other orders. Resolve before this call, including clock and counter reads. -/
def incompleteAttemptsWith {α : Type} (frame : Database)
    (finish : Resolved.Statement → StatementRun.Alternative → Except String α)
    (parameters : List Value) (connection : Connection)
    (stmt : Resolved.Statement) (clock : Int) : List (Except String α) :=
  match stmt with
  | .insertSelect target cells query clauses returning algorithm subqueries none =>
    let database := connection.state.database
    let context := Resolved.statementContext clock (connection.state.counters.view stmt.counterReads)
      parameters frame subqueries
    let streaming := !Resolved.Statement.collectsSource target query subqueries returning none
    match database.table target, query.productionAttempts context frame streaming with
    | some table, some orders =>
      orders.map (insertOrderAttempt frame finish parameters connection clock target cells query
        clauses returning algorithm subqueries table)
    | _, _ => []
  | .createTableAs .. =>
    let counters := connection.state.counters.view stmt.counterReads
    let run := runStatement clock counters parameters stmt connection.state.database none frame
    (run.effects.filter Effect.isModeled).map fun effect => finish stmt { effect }
  | .insertSelect _ _ _ _ _ _ _ (some _)
  | .createView .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn ..
  | .rewrite _ | .dropColumn .. | .drop .. | .begin | .commit | .rollback
  | .insert .. | .update .. | .upsert .. | .delete .. | .prepareError _ | .query .. | .setting .. => []

/-- Local statements read and write the same database. Record the transition
of each covered order for use by the host. -/
def incompleteAttempts (index : Nat) (parameters : List Value) (connection : Connection)
    (stmt : Resolved.Statement) (after : ResolveState) (clock : Int) :
    List (Except String StatementExecution.Traced) :=
  incompleteAttemptsWith connection.state.database
    (fun s => StatementExecution.traceAlternative index parameters connection s after clock)
    parameters connection stmt clock

/-- Additional execution witnesses for a step whose complete listing stopped.
Retain the stopped branch even when this list is nonempty. The regular
execution list already contains every witness on a fully covered step. -/
def partialExecutions (context : ResolveContext) (clock : Option Clock) (index : Nat)
    (connection : Connection) (statement : Syntax.Statement) (parameters : List Value) :
    List StatementExecution :=
  runScriptStepWith (fun _ => []) (fun _ _ _ _ _ => [])
    context clock index connection statement parameters fun stmt after value =>
      (incompleteAttempts index parameters connection stmt after value).filterMap fun attempt =>
        attempt.toOption.map StatementExecution.Traced.execution

end Belay.Sqlite.Model
