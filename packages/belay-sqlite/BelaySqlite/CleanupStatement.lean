import BelaySqlite.Execution
import BelayRelational.Finite

set_option doc.verso true

/-! A small public application over ordinary SQLite requests. Its evaluator
recognizes resolved operators. It reads the live table for each execution. -/

namespace BelaySqlite.Cleanup
open Belay.Sqlite.Model Belay.Relational BelayFoundations.Exec

/-- The one nullable integer column used in the sessions schema. -/
def schema : CatalogTable :=
  { columns := [{ name := name! "revoked_at", declaredType := some "INTEGER" }] }

/-- Build the ordinary table, retaining physical rowids and insertion order. -/
def database (rows : List Row) : Database :=
  .ofTables [(name! "sessions", ⟨schema, rows⟩)]

/-- A fresh connection with known counters and the pinned profile settings. -/
def initial (rows : List Row) : Session :=
  { connection := { database := database rows, counters := .newConnection,
                    foreignKeys := Profile.pinned.foreignKeys,
                    recursiveTriggers := Profile.pinned.recursiveTriggers } }

/-- The five operations a client can request. -/
inductive Command where
  /-- Start a transaction. -/
  | start
  /-- Read the number of matching sessions. -/
  | count
  /-- Delete all matching sessions. -/
  | purge
  /-- Commit. -/
  | save
  /-- Roll back. -/
  | undo
  deriving DecidableEq, Repr

/-- Written syntax for a fixed polarity. True selects revoked sessions
with IS NOT NULL. False selects active sessions with IS NULL. -/
def request (b : Bool) (cmd : Command) : Request :=
  let p := Syntax.Expr.compare (if b then .isNot else .is) (.identifier (name! "revoked_at") .none) .null
  let table := name! "sessions"
  let stmt : Syntax.Statement := match cmd with
    | .count => .select [.expression (.callStar "count") none "count(*)"]
        (some {table, alias := none}) [] (some p) [] [] none none
    | .purge => .delete table (some p)
    | .start => .begin .plain
    | .save => .commit
    | .undo => .rollback
  ⟨stmt, []⟩

/-- Actual comparison produced by resolving IS NULL or IS NOT NULL
on the integer column. Keep the affinity and collation from the resolver. -/
def predicate (b : Bool) : Resolved.Expr :=
  .compare (if b then .isNot else .is) (some .integer) (.column 0) (.literal .null) .binary

/-- Resolved shape supported by the count operator. Slot zero is the
first column of the only table. -/
def query (b : Bool) : Resolved.Query :=
  { sources := [⟨.inner, .table 0, none⟩], filter := some (predicate b),
    aggregate := true, groupBy := [], columns := [.aggregate .countRows],
    names := ["count(*)"], orderBy := [], offset := 0, limit := none }

/-- Select by storage class. Equal timestamps remain separate rows. -/
def selected (b : Bool) (r : Row) : Bool :=
  if r.values.headD .null == .null then !b else b

/-- Restrict occurrences while retaining the entire physical row. -/
def pick (b : Bool) (rows : List Row) : List Row :=
  ((Family.ofList rows).select (selected b)).rows

/-- A global COUNT returns one row even on empty input. DELETE instead
publishes the retained rows and increments the counters by the exact count. -/
def scan (db : Database) (b write : Bool) : Program Ops Effect :=
  match db.table 0 with
  | none => .gap "Missing table at slot zero"
  | some t =>
    let n := (pick b t.rows).length
    if write then .ret (.done (db.setRows 0 (pick (!b) t.rows)) { changes := some n, total := n })
    else .ret (.rows [[.integer n]] db)

/-- A scoped extension for the declared single-table schema. Check the
catalog, resolved clauses, column and write rules before taking the fast
path. Reject every other shape, including RETURNING. -/
def evaluate : Evaluate := fun f =>
  let db := f.connection.database
  let stmt := f.handle.bound
  if db.catalog ≠ (database []).catalog then unsupported f
  else if stmt = .query (query true) [] then scan db true false
  else if stmt = .query (query false) [] then scan db false false
  else if stmt = .delete 0 (some (predicate true)) [] [] none then scan db true true
  else if stmt = .delete 0 (some (predicate false)) [] [] none then scan db false true
  else unsupported f

end BelaySqlite.Cleanup
