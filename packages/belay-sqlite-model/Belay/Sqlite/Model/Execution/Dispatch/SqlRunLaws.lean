module

public import Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
public import Belay.Sqlite.Model.Execution.Dispatch.SupportedSql
public import Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
import all Belay.Sqlite.Model.Execution.Dispatch.SupportedSql

public section

set_option doc.verso true

/-! Equations for comparing a pass over the statements with SQL execution. -/

namespace Belay.Sqlite.Model

/-- At each position, advancing uses the statement run at that position's clock.
Proof sketch: unfold the single step. -/
theorem advance_eq (position : Nat) (statement : Resolved.Statement) (parameters : List Value) (state : SqlState) :
    advance position statement parameters state =
      advanceRun position statement state (SqlState.statementRun state (state.clock position) parameters statement) := by
  rfl

/-- Each resolved script starts at position zero with the given database and no open transaction.
Proof sketch: unfold the initial state wrapper. -/
theorem runSql_eq (script : List (Resolved.Statement × List Value)) (database : Database) :
    runSql script database = runSqlFrom 0 script { database := database } := by
  rfl

/-- An empty script needs no support checks at any position or state.
Proof sketch: use the empty case of the recursion. -/
theorem supportedSqlFrom_nil (position : Nat) (state : SqlState) :
    supportedSqlFrom position [] state = true := by
  rfl

/-- At each position, the current statement must be ready. Only a continuing
transition requires support for the remaining statements in the next state.
Proof sketch: unfold one step of the support check. -/
theorem supportedSqlFrom_cons (position : Nat) (statement : Resolved.Statement) (parameters : List Value)
    (rest : List (Resolved.Statement × List Value)) (state : SqlState) :
    supportedSqlFrom position ((statement, parameters) :: rest) state =
      ((SqlState.statementRun state (state.clock position) parameters statement).ready &&
        match advanceRun position statement state
            (SqlState.statementRun state (state.clock position) parameters statement) with
        | .halt _ => true
        | .next next => supportedSqlFrom (position + 1) rest next) := by
  rfl

end Belay.Sqlite.Model
