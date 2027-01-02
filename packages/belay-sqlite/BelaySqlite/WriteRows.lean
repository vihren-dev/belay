import BelaySqlite.WriteSchema

set_option doc.verso true

/-! Literal writes. Keep the table, evaluated values and reached rows
of the same attempt available to the RETURNING projection. -/

namespace BelaySqlite.Write
open Belay.Sqlite.Model

/-- A missing target cannot produce a SQLite reply. A checked handle
against an admitted catalog should always find its table. -/
def missing (db : Database) : Change :=
  ⟨{ effect := .error (.unmodeled, db), ready := true }, none⟩

/-- Apply a resolved literal write or schema edit. Supply the counters
visible to the statement. A plain UPDATE requires order independence on
success. With rules, the row engine supplies the actual write order.
Queries, INSERT SELECT and controls have their own dispatch. -/
def localChange (clock : Int) (counters : Counters) (parameters : List Value)
    (db : Database) (statement : Resolved.Statement) : Change :=
  let context := fun subs => Resolved.statementContext clock counters parameters db subs
  match statement with
  | .insert target rows returning subs rules =>
    match db.table target with
    | none => missing db
    | some table =>
      let ctx := context subs
      let keys := db.keys target table
      let values := Resolved.rowsAt ctx table.shape.columns rows
      let result := LiteralData.inserted table values
      let effect := insertOutcome db target keys table values result
      let ready := LiteralData.insertReady keys table values result &&
        Resolved.subqueriesPlain subs && Resolved.cellsReady ctx rows &&
        !(returningExpressions returning).any (·.any Resolved.Expr.isFallibleCall)
      let run := StatementRun.withKeys effect ready (LiteralData.insertCounts effect keys table values)
        (rules.map fun r => insertKeys r clock target (db.catalog.writePolicy target table.shape none)
          [] values db subs.isEmpty)
      returningRows ctx returning run fun _ => result.rows.drop table.rows.length
  | .upsert target rows clauses returning algorithm subs rules =>
    match db.table target with
    | none => missing db
    | some table =>
      let ctx := context subs
      let keys := db.keys target table
      let policy := db.catalog.writePolicy target table.shape algorithm
      let values := Resolved.rowsAt ctx table.shape.columns rows
      let steps := LiteralData.upsertSteps ctx keys policy clauses table values
      let summary := LiteralData.upsertSummary table steps
      let effect : Belay.Sqlite.Model.Effect := match summary with
        | .ok (result, _) => .ok (db.setRows target result.rows)
        | .error (reason, reached, _) => .error (reason, db.setRows target reached.rows)
      let ready := LiteralData.upsertReady keys table clauses values steps &&
        Resolved.subqueriesPlain subs && Resolved.cellsReady ctx rows && upsertJsonReady clauses returning
      let counts := LiteralData.upsertCounts keys clauses table.shape steps (match summary with
        | .ok _ => none
        | .error (reason, _, _) => some reason)
      let run := StatementRun.withKeys effect ready counts
        (rules.map fun r => insertKeys r clock target policy clauses values db subs.isEmpty algorithm)
      returningRows ctx returning run fun _ => (summary.toOption.map Prod.snd).getD []
  | .update target assignments filter returning subs rules =>
    match db.table target with
    | none => missing db
    | some table =>
      let ctx := context subs
      let keys := db.keys target table
      let result := LiteralData.updated ctx table assignments filter
      let effect := updateOutcome db target keys ctx table assignments filter result
      let ready := LiteralData.updateReady keys table assignments result &&
        Resolved.subqueriesPlain subs && updateJsonReady ctx table assignments filter returning &&
        (rules.isSome || !effect.isOk || LiteralData.updateKeysOrderIndependent keys table.rows result.rows)
      let chosen := table.scanRows.filter (LiteralData.selected ctx filter)
      let run := StatementRun.withKeys effect ready (LiteralData.changedCounts effect chosen.length)
        (rules.map fun r => updateKeys ctx r target table assignments filter db subs.isEmpty)
      returningRows ctx returning run fun _ =>
        chosen.map (LiteralData.assign ctx table.shape.columns assignments)
  | .delete target filter returning subs rules =>
    match db.table target with
    | none => missing db
    | some table =>
      let ctx := context subs
      let chosen := table.scanRows.filter (LiteralData.selected ctx filter)
      let effect := db.setRows target (LiteralData.deleted ctx table filter).rows
      let ready := Resolved.subqueriesPlain subs && deleteJsonReady ctx table filter returning
      let run := StatementRun.withKeys (.ok effect) ready (LiteralData.changedCounts (.ok db) chosen.length)
        (rules.map fun r => deleteKeys ctx r target table filter db subs.isEmpty)
      returningRows ctx returning run fun _ => chosen
  | .createTable .. | .createIndex .. | .createView .. | .createTrigger .. | .rewrite .. | .dropColumn ..
  | .addColumn .. | .drop .. => ⟨schema clock db statement, none⟩
  | .begin | .commit | .rollback | .setting .. | .prepareError .. | .query .. | .insertSelect .. => missing db

end BelaySqlite.Write
