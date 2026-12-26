module

public import Belay.Sqlite.Model.Catalog.KeyReadLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Expressions.StructureLaws
public import Belay.Sqlite.Model.Mutation.Ddl.DerivedColumnTableLaws
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Write.BackfillLaws
import Belay.Sqlite.Model.Catalog.AddColumnLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.IndexSupportLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
import Belay.Sqlite.Model.Resolution.Write.AssignmentLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AddColumnPlainStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CatalogChangeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.DerivedColumnBackfillLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.PlainUpdateLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRunAppendLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.StepTransitionLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.ScriptRunAllLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! A migration that adds a column, backfills it from an expression and registers triggers, as one
script (ADR 0017, S6). The state theorem names the connection that a successful run reaches. The table,
the catalog entry and the scan of the reached database are read from {name}`Belay.Sqlite.Model.Database.addDerivedColumn`. -/

namespace Belay.Sqlite.Model
open Resolved

/-- For every list of triggers, and every run of their CREATE TRIGGER statements with only modeled,
error-free outputs, the reached connection is the start connection with the triggers appended in order
({name}`Database.appendTrigger`) and some counters, and the run has one output for each trigger. Clock,
snapshot and both settings stay. Proof sketch: induction over the triggers with
{name}`createTrigger_step` for the first. -/
theorem createTriggers_state {context : ResolveContext} {clock : Option Clock}
    (triggers : List ((Identifier × CatalogTrigger) × List Value)) :
    ∀ {index : Nat} {connection : Connection},
    (runScriptFrom context clock index connection (triggers.map triggerStatement)).outputs.all
        (fun output => !output.isError && !output.endsRun) = true →
    ∃ counters, (runScriptFrom context clock index connection (triggers.map triggerStatement)).connection =
        { connection with state := { connection.state with
          database := (triggers.map (·.1)).foldl (fun database trigger => database.appendTrigger trigger.1 trigger.2)
            connection.state.database, counters } } ∧
      (runScriptFrom context clock index connection (triggers.map triggerStatement)).outputs.length =
        triggers.length := by
  induction triggers with
  | nil => intro index connection _; exact ⟨connection.state.counters, by cases connection; rfl, rfl⟩
  | cons trigger rest ih =>
    intro index connection success
    obtain ⟨output, next, _, step, noError, later⟩ := successful_script_cons success
    obtain ⟨counters, reached⟩ := createTrigger_step trigger.1.1 trigger.1.2 step noError
    obtain ⟨more, connectionEq, lengthEq⟩ := ih later
    refine ⟨more, ?_, ?_⟩
    · simp only [List.map_cons, runScriptFrom, triggerStatement, step]
      rw [connectionEq, reached]
      simp [Database.appendTrigger_eq]
    · simp only [List.map_cons, runScriptFrom, triggerStatement, step, List.length_cons]
      rw [lengthEq]

/-- For every original table with plain columns and wide aliased rows whose values
{name}`LiteralData.normalizeRow` preserves, and every script of ADD COLUMN of a
column without constraints, backfill of the column from a written value, and any number of CREATE TRIGGER
statements, if the run has only modeled, error-free outputs, then it has one output per statement and
reaches the start connection with the database {name}`Database.addDerivedColumn` and some counters. Clock,
snapshot and both settings stay. The written value must resolve, in the scope of the table with the added
column, to an expression of the old columns whose assigned form is context-free, and the new name must be
absent from the table. Both settings are off, and the catalog after ADD COLUMN must select no trigger for an
UPDATE of the new column. Other triggers, indexes and tables are unrestricted. Proof sketch: peel the
successful steps; ADD COLUMN gives the extended table ({name}`addColumn_plain_step`), the backfill stores
the computed rows ({name}`Connection.afterWrite_backfill`) under the premises that the extended catalog and table laws
establish, and the triggers append ({name}`createTriggers_state`). -/
theorem derivedColumn_state {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {tableName : Identifier} {definition : Syntax.ColumnDefinition}
    {value : Syntax.Expr} {position : Nat} (table : Table) {derived : Resolved.Expr} {affinity : Option Affinity}
    (addValues updateValues : List Value) (triggers : List ((Identifier × CatalogTrigger) × List Value))
    (found : connection.state.database.catalog.findTable tableName = some (position, table.shape))
    (present : connection.state.database.table position = some table)
    (constraintFree : definition.constraints = [])
    (admitted : addColumnRestriction table.shape definition = none)
    (fresh : columnPosition table.shape.columns definition.name = none)
    (operand : resolveOperand context.profile.dqsDml
      (backfillScope position tableName table.shape (definedColumn table.shape.strict definition)) {} true value =
        .ok (derived, affinity))
    (below : derived.readsBelow table.shape.columns.length = true)
    (contextFree : (assignedExpression
      (backfillScope position tableName table.shape (definedColumn table.shape.strict definition))
      table.shape.columns.length value derived).ContextFree)
    (wide : table.RowsWide) (aliased : table.RowsAliased)
    (plain : ∀ old ∈ table.shape.columns, old.generated = none)
    (stable : ∀ row ∈ table.rows, LiteralData.normalizeRow table.shape.columns row.values = row.values)
    (foreign : connection.foreignKeys = false) (recursive : connection.recursiveTriggers = false)
    (noneFiring : (connection.state.database.catalog.addColumn position
      (definedColumn table.shape.strict definition)).triggersFiring
      { table := position, event := .update (some [table.shape.columns.length]) } = [])
    (success : (runScriptFrom context clock index connection
      (derivedColumnScript tableName definition value addValues updateValues triggers)).outputs.all
        (fun output => !output.isError && !output.endsRun) = true) :
    ∃ counters,
      (runScriptFrom context clock index connection
        (derivedColumnScript tableName definition value addValues updateValues triggers)).connection =
        { connection with state := { connection.state with
          database := connection.state.database.addDerivedColumn position table
            (definedColumn table.shape.strict definition)
            (assignedExpression
              (backfillScope position tableName table.shape (definedColumn table.shape.strict definition))
              table.shape.columns.length value derived)
            (triggers.map (·.1)),
          counters } } ∧
      (runScriptFrom context clock index connection
        (derivedColumnScript tableName definition value addValues updateValues triggers)).outputs.length =
          triggers.length + 2 := by
  obtain ⟨o1, c1, _, s1, e1, success⟩ := successful_script_cons success
  obtain ⟨k1, h1⟩ := addColumn_plain_step constraintFree admitted found present s1 e1
  have d1 : c1.state.database = connection.state.database.addColumn position
      (definedColumn table.shape.strict definition) .null := by rw [h1]
  obtain ⟨o2, c2, _, s2, e2, success⟩ := successful_script_cons success
  have extended : c1.state.database.catalog.findTable tableName = some (position,
      { table.shape with columns := table.shape.columns ++ [definedColumn table.shape.strict definition] }) := by
    rw [d1]
    rw [Database.addColumn_catalog]
    rw [Catalog.findTable_addColumn, found, Option.map_some]
    simp [Catalog.tableAt_of_findTable found]
  have extendedPresent : c1.state.database.table position =
      some (table.appendColumns [(definedColumn table.shape.strict definition, .null)]) := by
    rw [d1]; exact Database.table_addColumn _ _ present
  have noTrigger : c1.state.database.catalog.triggersFiring
      { table := position, event := .update (some [table.shape.columns.length]) } = [] := by
    rw [d1, Database.addColumn_catalog]; exact noneFiring
  have added : columnPosition (table.shape.columns ++ [definedColumn table.shape.strict definition])
      definition.name = some table.shape.columns.length :=
    columnPosition_append_new fresh (by rw [(definedColumn_fields _ _).1, Identifier.sameName_self])
  let column := definedColumn table.shape.strict definition
  have newPlain : column.generated = none := (definedColumn_fields _ _).2
  have reached : ∃ counters, c2 = { c1 with state := { c1.state with
      database := c1.state.database.setRows position (table.addDerivedColumn column (assignedExpression (backfillScope position tableName table.shape column)
        table.shape.columns.length value derived)).rows, counters } } := by
    obtain ⟨_, _, -, resolution, -⟩ := runScriptStep_ran s2
    obtain ⟨rfl, rfl⟩ := backfill_resolution (state := c1.resolveState) (tableName := tableName)
      (table := table.shape) extended added newPlain operand (by rw [h1]; exact foreign)
      (by rw [h1]; exact recursive) noTrigger resolution
    have step := s2
    rw [runScriptStep_plainUpdate_eq resolution] at step
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    simp only [extendedPresent] at step
    split at step <;> try contradiction
    split at step
    · cases step
      apply Connection.afterWrite_backfill _ _ _ (statementContext_nil_rowFree _ _ _ _) _ wide aliased
        (assignedExpression_readsBelow (scope := backfillScope position tableName table.shape column)
          (position := table.shape.columns.length) (expression := value) below) plain newPlain contextFree stable
    · cases step
      cases e2
  obtain ⟨k2, h2⟩ := reached
  obtain ⟨k3, h3, count⟩ := createTriggers_state triggers success
  have run : runScriptFrom context clock index connection
      (derivedColumnScript tableName definition value addValues updateValues triggers) =
      { outputs := o1 :: o2 :: (runScriptFrom context clock (index + 1 + 1) c2 (triggers.map triggerStatement)).outputs,
        connection := (runScriptFrom context clock (index + 1 + 1) c2 (triggers.map triggerStatement)).connection } := by
    simp only [derivedColumnScript, runScriptFrom, s1, s2]
  rw [run]
  refine ⟨k3, ?_, ?_⟩
  · simp only
    subst h2
    rw [h3]
    subst h1
    simp [Database.addDerivedColumn_eq, column]
  · simp only [List.length_cons, count]

/-! The success law of the derived-column migration without triggers (ADR 0017, S6): ADD COLUMN of a
column without constraints, then {lit}`UPDATE t SET c = e` of that column, runs with no error output when
the two statements resolve as the migration needs and the written value cannot fail. -/

/-- For every connection, table, migration without triggers and values bound to its two statements, the
run of the migration has only outputs that are neither an error nor an end of the run, when all of these
hold, with {lit}`column` the column that {name}`definedColumn` makes of the definition and {lit}`width` the
number of old columns:

* the catalog finds the table at the position, and the database holds it there;
* ADD COLUMN resolves to the addition of {lit}`column` at the position, with no check of a populated table;
* {lit}`column` is not a {lit}`STRICT` typed column, and the table has no column with its name;
* the written value resolves in the scope of the table with {lit}`column` to the expression;
* with {lit}`column` added to the catalog, the UPDATE resolves, and its exact event fires no trigger;
* both settings of the connection are off;
* {name}`LiteralData.normalizeRow` preserves the old values of each row,
* the rows of the table are admitted ({name}`Table.Admitted`), keep NOT NULL, fit their types, pass their
  checks, and are unique for the keys of the database after ADD COLUMN;
* every check of the table and every key of the database after ADD COLUMN read only old columns, the rowid
  alias is ready and is an old column, and no old column is generated;
* the assigned expression reads only old columns, has no fallible call and does not read the clock, and the
  resolved UPDATE reads no counter.

The law covers no trigger, and it says nothing about the database that the run reaches
({name}`derivedColumn_state` does). Proof sketch: ADD COLUMN of a column without a default, NOT NULL or
check succeeds on every table ({name}`runScriptStep_ordinary_ok`); the UPDATE resolves to the backfill
({name}`backfill_resolution`), and {name}`runStatement_backfill_ok` gives its successful run. -/
theorem derivedColumn_script_ok {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {tableName : Identifier} {definition : Syntax.ColumnDefinition}
    {value : Syntax.Expr} {position : Nat} (table : Table) {derived : Resolved.Expr} {affinity : Option Affinity}
    (addValues updateValues : List Value)
    (found : connection.state.database.catalog.findTable tableName = some (position, table.shape))
    (present : connection.state.database.table position = some table)
    (addResolves : ∃ after, resolveStatement context connection.resolveState (.addColumn tableName definition) =
      .ok (.addColumn position (definedColumn table.shape.strict definition) false, after))
    (loose : (definedColumn table.shape.strict definition).strictType = none)
    (fresh : columnPosition table.shape.columns definition.name = none)
    (operand : resolveOperand context.profile.dqsDml
      (backfillScope position tableName table.shape (definedColumn table.shape.strict definition)) {} true value =
        .ok (derived, affinity))
    (updateResolves : ∃ resolution, resolveStatement context
      { connection.resolveState with
        catalog := connection.state.database.catalog.addColumn position (definedColumn table.shape.strict definition) }
      (.update tableName [(definition.name, value)] none [] []) = .ok resolution)
    (noneFiring : (connection.state.database.catalog.addColumn position
      (definedColumn table.shape.strict definition)).triggersFiring
      { table := position, event := .update (some [table.shape.columns.length]) } = [])
    (foreign : connection.foreignKeys = false) (recursive : connection.recursiveTriggers = false)
    (admitted : table.Admitted) (notNull : table.NotNull) (fits : table.TypesFit) (holds : table.ChecksHold)
    (unique : table.KeysUnique ((connection.state.database.addColumn position
      (definedColumn table.shape.strict definition) .null).keys position
        (table.appendColumns [(definedColumn table.shape.strict definition, .null)])))
    (checksBelow : ∀ check ∈ table.shape.allChecks, check.condition.readsBelow table.shape.columns.length = true)
    (keysBelow : ∀ key ∈ (connection.state.database.addColumn position
      (definedColumn table.shape.strict definition) .null).keys position
        (table.appendColumns [(definedColumn table.shape.strict definition, .null)]),
      key.readsBelow table.shape.columns.length = true)
    (plain : ∀ old ∈ table.shape.columns, old.generated = none)
    (stable : ∀ row ∈ table.rows, LiteralData.normalizeRow table.shape.columns row.values = row.values)
    (alias : LiteralData.aliasReady table.shape = true)
    (aliasBelow : table.shape.rowidAlias.all (· < table.shape.columns.length) = true)
    (assignedBelow : (assignedExpression
      (backfillScope position tableName table.shape (definedColumn table.shape.strict definition))
      table.shape.columns.length value derived).readsBelow table.shape.columns.length = true)
    (safe : (assignedExpression
      (backfillScope position tableName table.shape (definedColumn table.shape.strict definition))
      table.shape.columns.length value derived).any Resolved.Expr.isFallibleCall = false)
    (free : (Statement.update position [(table.shape.columns.length, assignedExpression
      (backfillScope position tableName table.shape (definedColumn table.shape.strict definition))
      table.shape.columns.length value derived)] none [] [] none).readsClock = false)
    (noCounters : (Statement.update position [(table.shape.columns.length, assignedExpression
      (backfillScope position tableName table.shape (definedColumn table.shape.strict definition))
      table.shape.columns.length value derived)] none [] [] none).counterReads = []) :
    (runScriptFrom context clock index connection
      (derivedColumnScript tableName definition value addValues updateValues [])).outputs.all
        (fun output => !output.isError && !output.endsRun) = true := by
  obtain ⟨after1, resolved1⟩ := addResolves
  have defaults := definedColumn_defaults table.shape.strict definition
  have read : readDefaultValue (definedColumn table.shape.strict definition) = .ok .null := defaults.2
  have constantDefault : (definedColumn table.shape.strict definition).nonConstantDefault = false := defaults.1
  have nullable : (definedColumn table.shape.strict definition).notNull = false :=
    (definedColumn_constraints _ _).1
  have unchecked : (definedColumn table.shape.strict definition).checks = [] := (definedColumn_constraints _ _).2
  have noReads : (Statement.addColumn position (definedColumn table.shape.strict definition)).counterReads = [] :=
    Statement.counterReads_nil (by simp [Statement.clockExpressions_addColumn])
  obtain ⟨o1, c1, s1, e1, n1⟩ := runScriptStep_ordinary_ok (clock := clock) (index := index)
    (parameters := addValues) (value := 0)
    (database := connection.state.database.addColumn position (definedColumn table.shape.strict definition) .null)
    resolved1 (by rw [Statement.isControl_eq]) (by intro _ _ same; cases same) (by simp [statementClock, Statement.readsClock,
      Statement.clockExpressions_addColumn])
    (by simp only [SqlState.statementRun, runStatement, constantDefault, read, noReads, Counters.firstUnknown_nil]; rfl)
    (by simp [SqlState.statementRun, runStatement])
    (by simp [SqlState.statementRun, runStatement, Model.step, present, (definedColumn_fields _ _).2, constantDefault, read, nullable, unchecked])
    (by simp [statementOutput])
  have extended : (connection.state.database.addColumn position (definedColumn table.shape.strict definition)
      .null).catalog.findTable tableName = some (position,
        { table.shape with columns := table.shape.columns ++ [definedColumn table.shape.strict definition] }) := by
    rw [Database.addColumn_catalog]
    rw [Catalog.findTable_addColumn, found, Option.map_some]
    simp [Catalog.tableAt_of_findTable found]
  rw [Database.addColumn_catalog] at extended
  have present1 : c1.state.database.table position =
      some (table.appendColumns [(definedColumn table.shape.strict definition, .null)]) := by
    rw [n1]; exact Database.table_addColumn _ _ present
  have added : columnPosition (table.shape.columns ++ [definedColumn table.shape.strict definition])
      definition.name = some table.shape.columns.length :=
    columnPosition_append_new fresh (by
      rw [(definedColumn_fields _ _).1, Identifier.sameName_self])
  obtain ⟨⟨resolved2, after2⟩, resolved2Eq⟩ := updateResolves
  obtain ⟨rfl, rfl⟩ := backfill_resolution (state := { connection.resolveState with
      catalog := connection.state.database.catalog.addColumn position (definedColumn table.shape.strict definition) })
    extended added (definedColumn_fields _ _).2 operand foreign recursive noneFiring resolved2Eq
  have resolved2 : resolveStatement context c1.resolveState (.update tableName [(definition.name, value)] none [] []) =
      .ok (.update position [(table.shape.columns.length, assignedExpression
        (backfillScope position tableName table.shape (definedColumn table.shape.strict definition))
        table.shape.columns.length value derived)] none [] [] none,
        { connection.resolveState with
          catalog := connection.state.database.catalog.addColumn position
            (definedColumn table.shape.strict definition) }) := by
    rw [n1]; simpa only [Connection.resolveState, Database.addColumn_catalog] using resolved2Eq
  have run := runStatement_backfill_ok 0 (c1.state.counters.view [])
    updateValues present1 admitted notNull fits holds (by rw [n1]; exact unique) checksBelow
    (by rw [n1]; exact keysBelow) nullable loose unchecked (definedColumn_fields _ _).2 plain
    alias aliasBelow assignedBelow safe stable
  obtain ⟨ready2, single2, effect2⟩ := run
  obtain ⟨o2, c2, s2, e2, -⟩ := runScriptStep_ordinary_ok (clock := clock) (index := index + 1)
    (parameters := updateValues) (value := 0) resolved2 (by rw [Statement.isControl_eq]) (by intro _ _ same; cases same)
    (by simp [statementClock, free])
    (by simp only [SqlState.statementRun, noCounters]; rw [ready2, Counters.firstUnknown_nil]; rfl)
    (by simp only [SqlState.statementRun, noCounters]; exact single2)
    (by simp only [SqlState.statementRun, noCounters]; exact effect2)
    (by simp [statementOutput, SqlTransition.counted, SqlState.publish, present1])
  have quiet1 := (runScriptStep_continued s1).2
  have quiet2 := (runScriptStep_continued s2).2
  simp [derivedColumnScript, runScriptFrom, s1, s2, e1, e2, quiet1, quiet2]

end Belay.Sqlite.Model
