import Belay.Sqlite.Model.Programs.Clock.SqlExecution

/-! ADR 0004 observations follow production transitions, including open transactions.
An observation holds the database itself, with its catalog, so the schema after each
statement comes from execution. This module neither executes SQLite nor asserts native
correspondence. -/

namespace Belay.Sqlite.Model.Conformance

set_option doc.verso true in
/-- Sort rows by physical rowid for comparison. An empty table gives {lean}`([] : List Row)`. -/
def sortRows (rows : List Row) : List Row :=
  rows.mergeSort (fun a b => decide (a.rowid ≤ b.rowid))

/-- Observe a database: its catalog, and the rows of each object in rowid order. -/
def observeDatabase (database : Database) : Database :=
  { database with rows := database.rows.map sortRows }

/-- A snapshot preserves both views and the exact modeled failure position. -/
structure Observation where
  visible : Database
  persisted : Database
  transactionOpen : Bool
  error : Option (Nat × ExecutionError)
  deriving Repr, DecidableEq

/-- Observe terminal and intermediate outcomes using the production view helpers. -/
def observeOutcome (outcome : Outcome) : Observation :=
  { visible := observeDatabase outcome.database
    persisted := observeDatabase outcome.persistedDatabase
    transactionOpen := match outcome with | .pending .. => true | _ => false
    error := match outcome with
      | .success _ => none
      | .failure position reason _ => some (position, reason)
      | .pending _ _ error => error }

/-- An intermediate state is observed without closing or committing its transaction. -/
def observeState (state : SqlState) : Observation :=
  observeOutcome (state.finish (.success state.database))

end Belay.Sqlite.Model.Conformance
