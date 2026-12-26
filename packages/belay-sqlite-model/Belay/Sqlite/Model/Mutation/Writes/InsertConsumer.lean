module

public import Belay.Core.Effects.Exec
public import Belay.Sqlite.Model.Query.Exec -- shake: keep
public import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.LiteralData
open Belay.Core.Effects

/-- The write requested by the INSERT SELECT consumer. -/
inductive InsertOp : Type → Type 1 where
  /-- Attempt one row and return its outcome, including a possible conflict. -/
  | write (values : List Value) : InsertOp UpsertStep

/-- A consumer inside the statement cannot open a new statement frame. -/
inductive InsertScope : Type → Type → Type 1

/-- A row writer that can run in a larger statement program. -/
class InsertSink (M : Type → Type u) where
  /-- Write the supplied cells and report the reached step. -/
  write : List Value → M UpsertStep

/-- Record the request so that the interpreter supplies the actual table. -/
instance : InsertSink (Program InsertOp InsertScope) where
  write values := .call (.write values) .ret

/-- Retain the steps in reverse order. A successful IGNORE requests the
next row. A terminal conflict ends demand with that step recorded. -/
@[expose] def consumeInsert {M : Type → Type u} [Monad M] [InsertSink M]
    (acc : List UpsertStep) (values : List Value) : M (List UpsertStep × Bool) := do
  let step ← InsertSink.write values
  return (step :: acc, step.result.isOk)

/-- The handler writes against the current table. On a conflict, the
table before the failed row is still available for the statement policy. -/
@[expose] def insertHandler (context : Resolved.EvalContext) (keys : List UniqueKey)
    (policy : Resolved.ConflictPolicy) (clauses : List Resolved.ConflictClause) :
    Handler InsertOp InsertScope (StateM Table) where
  call
    | .write values => fun table =>
      let result := upsertRow context keys policy clauses table values
      (⟨table, values, result⟩, match result with
        | .error _ => table
        | .ok (next, _) => next)
  scope tag := nomatch tag

/-- Deliver one concrete order to the writer. Only demanded rows reach
the handler. The resulting trace includes the first failing step, if any. -/
def insertStream (context : Resolved.EvalContext) (keys : List UniqueKey)
    (policy : Resolved.ConflictPolicy) (clauses : List Resolved.ConflictClause)
    (table : Table) (values : List (List Value)) : List UpsertStep :=
  let program := SourceProduction.deliver (M := Program InsertOp InsertScope) consumeInsert [] values
  ((program.fold (insertHandler context keys policy clauses)) table).1.reverse

end Belay.Sqlite.Model.LiteralData
