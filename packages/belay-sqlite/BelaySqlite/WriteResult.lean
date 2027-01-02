import BelaySqlite.Execution
import BelaySqlite.ReadOrder
import BelaySqlite.WriteSource

set_option doc.verso true

/-! A write supplies one image, its counts and its RETURNING rows.
Only delivery order remains open after this point. -/

namespace BelaySqlite.Write
open Belay.Sqlite.Model BelayFoundations.Exec

/-- A completed attempt. For a schema edit supply only the run. For a
successful RETURNING, even a write of zero rows supplies a row list. -/
structure Change where
  /-- Storage, counter changes and support of this branch. -/
  run : StatementRun
  /-- Evaluated row values before choosing their delivery order. -/
  rows : Option (List (List Value)) := none

/-- Evaluate RETURNING against the rows actually written. When the row
engine ran triggers or key actions it also recorded the target rows.
Otherwise obtain those rows from the plain write, only on demand. -/
def returningRows (context : Resolved.EvalContext) (columns : List (Resolved.Expr × String))
    (run : StatementRun) (plain : Unit → List Row) : Change :=
  if columns.isEmpty || !run.effect.isOk then ⟨run, none⟩ else
    let written := match run.keyRows with
      | some rows => rows
      | none => plain ()
    ⟨run, some (written.map fun row => columns.map fun col => col.1.eval context row.values)⟩

/-- Translate row and schema failures before publication. For example,
FAIL and ABORT have the same code and distinct effects. Control and
preparation failures belong to the enclosing statement driver. -/
def failure : ExecutionError → Option RuntimeError
  | .constraintViolation => some .constraintViolation
  | .constraintFail => some .constraintFail
  | .constraintRollback => some .constraintRollback
  | .databaseFull => some .databaseFull
  | .integerOverflow => some .integerOverflow
  | .datatypeMismatch => some .datatypeMismatch
  | .functionError => some .functionError
  | .nullColumnDefault => some .nullColumnDefault
  | .nonConstantColumnDefault => some .nonConstantColumnDefault
  | .checkColumnDefault => some .checkColumnDefault
  | .referenceColumnDefault => some .referenceColumnDefault
  | .generatedColumn .stored => some (.generatedColumn .stored)
  | .generatedColumn .notNull => some (.generatedColumn .notNull)
  | .generatedColumn .strictType => some (.generatedColumn .strictType)
  | .generatedColumn .check => some (.generatedColumn .check)
  | .prepare .. | .transactionAlreadyActive | .noActiveTransaction | .unmodeled => none

/-- Emit one effect. Use a fresh range of sites for the permutation of
RETURNING rows. Zero replay uses the sorted bag sample.
Reordering cannot change the image or any counter. A
failed attempt keeps the reached image for the connection's conflict policy. -/
def emit (key : Decision) (change : Change) : Program Ops BelaySqlite.Effect :=
  if !change.run.ready then
    .gap s!"Statement {key.statement} has an unsupported write. Check the target schema and write rules."
  else
  match change.run.effect with
  | .error (reason, reached) =>
    match failure reason with
    | some error => .ret (.error error reached change.run.counts)
    | none => .gap s!"Statement {key.statement} has an unmodeled write error. Check the failing write."
  | .ok db =>
    match change.rows with
    | none => .ret (.done db change.run.counts)
    | some rows =>
      let sample := sortTie rows
      Read.permuteThen key sample sample.length rfl fun ys => .ret (.rows ys db change.run.counts)

end BelaySqlite.Write
