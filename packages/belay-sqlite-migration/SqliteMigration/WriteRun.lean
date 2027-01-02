import SqliteMigration.Interaction
import SqliteMigration.WriteSource
import Belay.Sqlite.Model.Mutation.Writes.InsertConsumerLaws
import BelaySqlite

set_option doc.verso true

/-! Compare a complete run before the host observes its effects. -/

namespace SqliteMigration.WriteRun
open Belay.Sqlite.Model BelaySqlite.Write

/-- True for schema edits and literal writes, including those with
subqueries, key checks or trigger programs. Query-fed writes require
the additional production comparison. -/
def localStatement : Resolved.Statement → Bool
  | .insert .. | .upsert .. | .update .. | .delete ..
  | .createTable .. | .addColumn .. | .createIndex .. | .createView ..
  | .createTrigger .. | .drop .. | .rewrite .. | .dropColumn .. => true
  | .begin | .commit | .rollback | .setting .. | .prepareError .. | .insertSelect .. | .query .. => false

/-- For every local statement, database, clock, counters and bindings,
the entire run matches the reference. This includes readiness, errors,
counts and the rows supplied by key and trigger execution. It does not
compare the separately projected RETURNING list. Proof sketch: split
on the statement and target table. The projection preserves the run. -/
theorem local_run (now : Int) (counts : Counters) (values : List Value)
    (db : Database) (stmt : Resolved.Statement) (scope : localStatement stmt = true) :
    (localChange now counts values db stmt).run = runStatement now counts values stmt db := by
  cases stmt <;> first | contradiction | rfl |
    (simp only [localChange, runStatement]; split <;> simp_all only [returning_run] <;> rfl)

/-- Every single source, even one that stops with a fault, gives
the same run as the reference consumer. No bound on the number of
rows or trigger actions is assumed. Proof sketch: substitute the
verified equality of the effect handler and the pure row loop. -/
theorem consume_run (clock : Int) (ctx : Resolved.EvalContext) (db : Database)
    (target : Nat) (table : Table) (cells : List Resolved.SourceCell)
    (clauses : List Resolved.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (rules : Option Resolved.WriteRules) (plain : Bool) (source : SourceProduction) :
    consume clock ctx db target table cells clauses algorithm rules plain source =
      insertSelectOutcome clock ctx db target table cells clauses algorithm rules plain source := by
  unfold consume insertSelectOutcome
  simp only [LiteralData.insertStream_eq]
  generalize LiteralData.upsertSummary table _ = summary
  cases summary with
  | ok pair => cases pair; rfl
  | error triple => rcases triple with ⟨_, _, _⟩; rfl

/-- On every source rowid constraint and run, transfer compatibility
is the same on both engines. Proof sketch: split on the proposed
transfer and the terminal effect. -/
theorem transfer_eq (ids : Option (List Int)) (run : StatementRun) :
    transfer ids run = insertSelectTransferReady ids run := by
  unfold transfer insertSelectTransferReady
  cases ids <;> cases run.effect <;> rfl

/-- For any existing target and a nonempty complete source listing,
the reference readiness test equals the new batch test together with
the rule count and common expression checks. In particular, transfer
compatibility is required on the main run only. This statement does
not assume that the write succeeds. Proof sketch: unfold the reference
dispatch, replace each consumer and transfer check by its equivalent,
then regroup the Boolean tests. -/
theorem query_ready (clock : Int) (counts : Counters) (params : List Value)
    (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (ret : List (Resolved.Expr × String))
    (alg : Option ConflictAlgorithm) (subs : List Resolved.Query) (rules : Option Resolved.WriteRules)
    (db : Database) (table : Table) (first : SourceProduction) (rest : List SourceProduction)
    (present : db.table target = some table)
    (produced : q.productions (Resolved.statementContext clock counts params db subs) db
      (!Resolved.Statement.collectsSource target q subs ret rules) = some (first :: rest)) :
    let ctx := Resolved.statementContext clock counts params db subs
    let run := consume clock ctx db target table cells clauses alg rules subs.isEmpty
    let ids := insertSelectTransferRowids target cells q table db rules db
    (insertSelectRun clock counts params target cells q clauses ret alg subs rules db).ready =
      (complete ids (some (run first) :: (rest.map run).map some) &&
       (rules.isNone || rest.isEmpty) && Resolved.subqueriesPlain subs &&
       Resolved.cellsReady ctx [Resolved.fixedCells cells] && upsertJsonReady clauses ret) := by
  simp only [insertSelectRun, present, produced, complete, transfer_eq, consume_run,
    List.all_map, Function.comp_def, Option.any_some]
  ac_rfl

end SqliteMigration.WriteRun
