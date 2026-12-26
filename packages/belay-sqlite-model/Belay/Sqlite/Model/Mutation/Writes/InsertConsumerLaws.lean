module

public import Belay.Sqlite.Model.Mutation.Writes.InsertConsumer
import all Belay.Sqlite.Model.Mutation.Writes.InsertConsumer
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.LiteralData
open Belay.Core.Effects

variable (ctx : Resolved.EvalContext) (keys : List UniqueKey)
    (policy : Resolved.ConflictPolicy) (clauses : List Resolved.ConflictClause)

/-- For every context, set of keys, policy, clause list, initial table,
input list and accumulator, reversing the trace from {name}`SourceProduction.deliver`
with {name}`consumeInsert` and {name}`insertHandler` gives the reversed
accumulator followed by {name}`upsertSteps`.
Proof sketch: induct on the input. A conflict stops immediately. A successful
write recurses on the new table with one further step in the accumulator. -/
theorem deliver_insert (table : Table) (values : List (List Value)) (acc : List UpsertStep) :
    (((SourceProduction.deliver (M := Program InsertOp InsertScope) consumeInsert acc values).fold
      (insertHandler ctx keys policy clauses)) table).1.reverse =
      acc.reverse ++ upsertSteps ctx keys policy clauses table values := by
  induction values generalizing table acc with
  | nil => simp [SourceProduction.deliver, upsertSteps]; rfl
  | cons row rest ih =>
    let result := upsertRow ctx keys policy clauses table row
    let step := UpsertStep.mk table row result
    let next := match result with
      | .error _ => table
      | .ok (t, _) => t
    change ((Program.fold (insertHandler ctx keys policy clauses)
      (if result.isOk then SourceProduction.deliver consumeInsert (step :: acc) rest
       else .ret (step :: acc))) next).1.reverse = _
    unfold upsertSteps
    cases h : upsertRow ctx keys policy clauses table row with
    | error reason => simp [result, h, step]; rfl
    | ok pair =>
      rcases pair with ⟨t, written⟩
      simpa [result, h, next, step, Except.isOk, Except.toBool] using ih t (step :: acc)

/-- For every context, set of keys, policy, clause list, initial table and
input list, {name}`insertStream` equals {name}`upsertSteps` on those inputs. Proof sketch: specialize
{name}`deliver_insert` to an empty initial trace. -/
theorem insertStream_eq (table : Table) (values : List (List Value)) :
    insertStream ctx keys policy clauses table values =
      upsertSteps ctx keys policy clauses table values :=
  deliver_insert ctx keys policy clauses table values []

end Belay.Sqlite.Model.LiteralData
