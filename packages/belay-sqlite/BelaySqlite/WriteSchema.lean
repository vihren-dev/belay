import BelaySqlite.WriteResult

set_option doc.verso true

/-! Apply an edit to the current catalog and data together. The catalog
predicted by preparation is insufficient for a populated table. -/

namespace BelaySqlite.Write
open Belay.Sqlite.Model

/-- Check the old rows before committing a catalog change. For example,
a unique index can fail even after its name and columns resolve. Use
only for schema statements. Other inputs have no modeled edit. -/
def edit (database : Database) (statement : Resolved.Statement) : Belay.Sqlite.Model.Effect :=
  match statement with
  | .createTable target name table =>
    if target == database.catalog.length && database.rows.length == database.catalog.length then
      .ok (database.createTableWithSequence name table)
    else .error (.unmodeled, database)
  | .addColumn target column refusesPopulated => match database.table target with
    | none => .error (.unmodeled, database)
    | some table =>
      if refusesPopulated && !table.rows.isEmpty then .error (.referenceColumnDefault, database)
      else if let some how := column.generated then
        match generatedFailure table column how with
        | some failure => .error (.generatedColumn failure, database)
        | none => .ok (database.extendColumn target column (addedGeneratedValue how))
      else if column.nonConstantDefault then
        if table.rows.isEmpty then .ok (database.addColumn target column .null)
        else .error (.nonConstantColumnDefault, database)
      else match readDefaultValue column with
      | .error _ => .error (.unmodeled, database)
      | .ok value =>
        if column.notNull && value == .null && !table.rows.isEmpty then
          .error (.nullColumnDefault, database)
        else if !table.rows.all (fun row => column.checks.all
            (LiteralData.checkHolds { row with values := row.values ++ [value] })) then
          .error (.checkColumnDefault, database)
        else .ok (database.addColumn target column value)
  | .createIndex target name index =>
    if target == database.catalog.length && database.rows.length == database.catalog.length then
      match database.table index.table with
      | none => .error (.unmodeled, database)
      | some table =>
        if index.unique && !LiteralData.uniqueRows index.uniqueKey table.rows then
          .error (.constraintViolation, database)
        else .ok { catalog := database.catalog.createIndex name index, rows := database.rows ++ [[]] }
    else .error (.unmodeled, database)
  | .createView target name view =>
    if target == database.catalog.length && database.rows.length == database.catalog.length then
      .ok { catalog := database.catalog.createView name view, rows := database.rows ++ [[]] }
    else .error (.unmodeled, database)
  | .createTrigger target name trigger =>
    if target == database.catalog.length && database.rows.length == database.catalog.length then
      .ok { catalog := database.catalog.createTrigger name trigger, rows := database.rows ++ [[]] }
    else .error (.unmodeled, database)
  | .drop positions _ => .ok (database.dropWithSequence positions)
  | .rewrite renamed =>
    if database.catalog.sameOutline renamed then .ok (database.renameWithSequence renamed)
    else .error (.unmodeled, database)
  | .dropColumn target index stored =>
    if database.runsDropColumn target index stored then .ok (database.dropColumn target index stored)
    else .error (.unmodeled, database)
  | .begin | .commit | .rollback | .setting .. | .prepareError .. | .query ..
  | .insert .. | .upsert .. | .insertSelect .. | .delete .. | .update .. => .error (.unmodeled, database)

/-- Resolve the data-dependent part of a schema edit. Dropping a parent
may first run foreign-key actions. A default that cannot be read is a
support gap even if the table has no rows. -/
def schema (clock : Int) (db : Database) (stmt : Resolved.Statement) : StatementRun :=
  let effect := edit db stmt
  match stmt with
  | .drop positions rules =>
    StatementRun.withKeys effect true {} (rules.map fun r => dropKeys r clock positions db)
  | .addColumn _ column _ =>
    { effect, ready := column.nonConstantDefault || (readDefaultValue column).toOption.isSome }
  | .begin | .commit | .rollback | .setting .. | .prepareError .. | .query ..
  | .insert .. | .upsert .. | .insertSelect .. | .delete .. | .update ..
  | .createTable .. | .createIndex .. | .createView .. | .createTrigger .. | .rewrite .. | .dropColumn .. => { effect, ready := true }

end BelaySqlite.Write
