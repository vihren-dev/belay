module

public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
public import Belay.Sqlite.Model.Mutation.Writes.InsertCells
public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Mutation.Writes.RowUpdate
public import Belay.Sqlite.Model.Mutation.Writes.UpsertRun
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
import all Belay.Sqlite.Model.Execution.Dispatch.PlainCounts
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.WriteOutcome
import all Belay.Sqlite.Model.Execution.State.KeyRun
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! What the support check of a plain write gives (ADR 0022, D3, slice 4). The statement theorems
of "rows in range", "rows wide", "rows stored" and "rows aliased" assume that the run of the
statement is ready ({lit}`StatementRun.ready`). For INSERT, UPDATE and an upsert without rules, the
run is ready only when the check of the data domain of the write passes ({lit}`LiteralData.insertReady`,
{lit}`LiteralData.updateReady` and {lit}`LiteralData.upsertReady`). These lemmas read that check
from the run. -/

namespace Belay.Sqlite.Model

/-- For every clock value, counters, parameter list, plain INSERT and database, and every table at the
target: if the run of {name}`runStatement` is ready, the check {name}`LiteralData.insertReady` passes for
the table, the supplied cells and the table with the rows inserted. Proof sketch: without rules the
support check of the run is a conjunction that starts with this check. -/
theorem runStatement_insert_ready {clock : Int} {counters : Counters} {parameters : List Value} {target : Nat}
    {rows : List (List Resolved.Cell)} {returning : List (Resolved.Expr × String)} {subqueries : List Resolved.Query}
    {database : Database} {table : Table}
    (ready : (runStatement clock counters parameters (.insert target rows returning subqueries none) database).ready = true)
    (found : database.table target = some table) :
    LiteralData.insertReady (database.keys target table) table
      (Resolved.rowsAt (Resolved.statementContext clock counters parameters database subqueries) table.shape.columns rows)
      (LiteralData.inserted table (Resolved.rowsAt (Resolved.statementContext clock counters parameters database subqueries)
        table.shape.columns rows)) = true := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys, found, Bool.and_eq_true] at ready
  exact ready.1.1.1

/-- For every clock value, counters, parameter list, plain UPDATE and database, and every table at the
target: if the run of {name}`runStatement` is ready, the check {name}`LiteralData.updateReady` passes for
the table, the assignments and the updated table. The statement does not depend on
{name}`LiteralData.updateMismatch`. Proof sketch: without rules the support check of the run is a
conjunction that starts with this check. -/
theorem runStatement_update_ready {clock : Int} {counters : Counters} {parameters : List Value} {target : Nat}
    {assignments : List (Nat × Resolved.Expr)} {filter : Option Resolved.Expr}
    {returning : List (Resolved.Expr × String)} {subqueries : List Resolved.Query}
    {database : Database} {table : Table}
    (ready : (runStatement clock counters parameters (.update target assignments filter returning subqueries none)
      database).ready = true) (found : database.table target = some table) :
    LiteralData.updateReady (database.keys target table) table assignments
      (LiteralData.updated (Resolved.statementContext clock counters parameters database subqueries) table assignments
        filter) = true := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys, found, Bool.and_eq_true] at ready
  exact ready.1.1.1

/-- For every clock value, counters, parameter list, upsert without rules and database, and every table at
the target: if the run of {name}`runStatement` is ready, the check {name}`LiteralData.upsertReady` passes for
the table, the clauses, the supplied cells and the reached rows ({name}`LiteralData.upsertSteps`).
Proof sketch: without rules the support check of the run is a conjunction that starts with this
check. -/
theorem runStatement_upsert_ready {clock : Int} {counters : Counters} {parameters : List Value} {target : Nat}
    {rows : List (List Resolved.Cell)} {clauses : List Resolved.ConflictClause}
    {returning : List (Resolved.Expr × String)} {algorithm : Option ConflictAlgorithm}
    {subqueries : List Resolved.Query} {database : Database} {table : Table}
    (ready : (runStatement clock counters parameters (.upsert target rows clauses returning algorithm subqueries none)
      database).ready = true) (found : database.table target = some table) :
    LiteralData.upsertReady (database.keys target table) table clauses
      (Resolved.rowsAt (Resolved.statementContext clock counters parameters database subqueries) table.shape.columns rows)
      (LiteralData.upsertSteps (Resolved.statementContext clock counters parameters database subqueries)
        (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses table
        (Resolved.rowsAt (Resolved.statementContext clock counters parameters database subqueries) table.shape.columns rows))
      = true := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys, found, Bool.and_eq_true] at ready
  exact ready.1.1.1

end Belay.Sqlite.Model
