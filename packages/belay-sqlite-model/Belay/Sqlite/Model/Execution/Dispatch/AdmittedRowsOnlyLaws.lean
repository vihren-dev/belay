module

import Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
public import Belay.Sqlite.Model.Catalog.DropShapeLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnValidLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedWriteReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyEngineLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowLocalInvariantLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

import Belay.Sqlite.Model.Mutation.Ddl.SequenceChangeLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

variable {sourceImage : Database}

/-- For every database, target, keys and result table, {name}`checkedWrite` gives a database that is
{name}`Database.RowsOnlyAt` the database, when the database has a table at the target. Proof sketch:
a passed check stores the rows; a failure keeps the database. -/
theorem checkedWrite_rowsOnly {database : Database} {target : Nat} {table : Table}
    (found : database.table target = some table) (keys : List UniqueKey) (result : Table) :
    database.RowsOnlyAt target (effectDatabase (checkedWrite database target keys result)) := by
  unfold checkedWrite
  split
  · exact .setRows found _
  · exact Database.RowsOnlyAt.refl _ _

/-- For every database, target, keys, table, supplied rows and result table, {name}`insertOutcome`
gives a database that is {name}`Database.RowsOnlyAt` the database, when the database has a table at the
target. Proof sketch: a refused rowid alias keeps the database, and the other case is
{name}`checkedWrite_rowsOnly`. -/
theorem insertOutcome_rowsOnly {database : Database} {target : Nat} {table : Table}
    (found : database.table target = some table) (keys : List UniqueKey) (rows : List (List Value))
    (result : Table) :
    database.RowsOnlyAt target (effectDatabase (insertOutcome database target keys table rows result)) := by
  unfold insertOutcome
  split
  · dsimp only
    split <;> exact Database.RowsOnlyAt.refl _ _
  · exact checkedWrite_rowsOnly found keys result

/-! The plain writes that only replace the rows of one table (ADR 0022, D3, slice 4). INSERT, UPDATE,
DELETE and upsert without foreign key rules and trigger programs store the rows of the target table
({lit}`Database.setRows`), or fail and keep the database. {lit}`Database.RowsOnlyAt` says this about
a database after the statement. So the atoms of the catalog ("catalog supported" and "rows shaped")
need one proof for the four forms instead of one for each. -/

/-- For every read image, plain statement of the four forms INSERT, UPDATE, DELETE and upsert (no rules), the
database of the effect of {name}`runStatement` on a database is {name}`Database.RowsOnlyAt` the
database at the target of the statement. Proof sketch: a missing table keeps the database; the other
cases are the lemmas {name}`insertOutcome_rowsOnly` and {name}`checkedWrite_rowsOnly`, and an upsert
stores the table of {name}`LiteralData.upsertSummary`, whether the last row succeeds or fails. -/
theorem runStatement_plain_rowsOnly (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) (database : Database) (target : Nat)
    (plain : (∃ rows returning subqueries, statement = .insert target rows returning subqueries none) ∨
      (∃ assignments filter returning subqueries,
        statement = .update target assignments filter returning subqueries none) ∨
      (∃ rows clauses returning algorithm subqueries,
        statement = .upsert target rows clauses returning algorithm subqueries none) ∨
      (∃ filter returning subqueries, statement = .delete target filter returning subqueries none)) :
    database.RowsOnlyAt target (effectDatabase (runStatement clock counters parameters statement database none sourceImage).effect) := by
  rcases plain with ⟨rows, returning, subqueries, rfl⟩ | ⟨assignments, filter, returning, subqueries, rfl⟩ |
    ⟨rows, clauses, returning, algorithm, subqueries, rfl⟩ | ⟨filter, returning, subqueries, rfl⟩
  · simp only [runStatement, Option.map_none, StatementRun.withKeys]
    split
    · exact Database.RowsOnlyAt.refl _ _
    · exact insertOutcome_rowsOnly ‹_› _ _ _
  · simp only [runStatement, updateOutcome, Option.map_none, StatementRun.withKeys]
    split
    · exact Database.RowsOnlyAt.refl _ _
    · rename_i found
      split
      · exact Database.RowsOnlyAt.refl _ _
      · exact checkedWrite_rowsOnly found _ _
  · simp only [runStatement, Option.map_none, StatementRun.withKeys]
    split
    · exact Database.RowsOnlyAt.refl _ _
    · rename_i found
      dsimp only
      split <;> exact .setRows found _
  · simp only [runStatement, Option.map_none, StatementRun.withKeys]
    split
    · exact Database.RowsOnlyAt.refl _ _
    · exact .setRows ‹_› _

/-! The statement theorem of the atom "rows shaped" (ADR 0022, D3, slice 4). A database is shaped when
it has one row list for each catalog object and no rows at a position without a table. CREATE appends
an object and an empty row list, ADD COLUMN and DROP change both lists together, and a write stores
the rows of a table. So the theorem needs no support check and no other atom. -/

/-- For every read image, clock value, counters, parameter list, resolved statement and database: if the database
satisfies "rows shaped" ({name}`Database.RowsShaped`), the effect of {name}`runStatement` satisfies it
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have one row list for each catalog object and no rows at a
position without a table, and any other error requires nothing. The theorem has no condition on the
connection, on the support check ({name}`StatementRun.ready`) or on other atoms, and it covers every
form of {name}`Resolved.Statement`. Proof sketch: a case for each form; CREATE appends an object and an
empty row list ({name}`Database.RowsShaped.append`), RENAME keeps the length of the catalog and its
tables ({name}`Database.RowsShaped.of_outline`), ADD COLUMN and DROP are
{name}`Database.RowsShaped.extendColumn` and {name}`Database.RowsShaped.drop`, a write without rules
stores the rows of one table ({name}`runStatement_plain_rowsOnly`), a write with rules is a write of
the row engine ({name}`rowsKeys_satisfies`, {name}`dropKeys_holds` with {name}`rowsShapedLaws`), and
a statement without writes keeps the database. -/
theorem runStatement_rowsShaped (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) {database : Database} (shaped : database.RowsShaped) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.RowsShaped := by
  cases statement with
  | createTableAs target name table _ _ _ =>
    apply materialized_own
    intro after copy
    apply copy.preserve rowsShapedLaws
    simp only [Database.createTableWithSequence_eq, Database.createTable_eq, Catalog.createTable_eq]
    have first := shaped.append ⟨name, .table table⟩
    split
    · exact first.append ⟨Catalog.sequenceName, .table Catalog.sequenceTable⟩
    · exact first
  | createTable target name table =>
    simp only [runStatement, step]
    split
    · simp only [Database.createTableWithSequence_eq, Database.createTable_eq, Catalog.createTable_eq]
      have first := shaped.append ⟨name, .table table⟩
      split
      · exact Effect.satisfies_of_effectDatabase (first.append ⟨Catalog.sequenceName, .table Catalog.sequenceTable⟩)
      · exact Effect.satisfies_of_effectDatabase first
    · exact Effect.satisfies_of_database shaped rfl
  | createIndex target name index =>
    simp only [runStatement, step, Catalog.createIndex_eq]
    split
    · split
      · exact Effect.satisfies_of_database shaped rfl
      · split
        · exact Effect.satisfies_of_database shaped rfl
        · exact Effect.satisfies_of_effectDatabase (shaped.append _)
    · exact Effect.satisfies_of_database shaped rfl
  | createView target name view =>
    simp only [runStatement, step, Catalog.createView_eq]
    split
    · exact Effect.satisfies_of_effectDatabase (shaped.append _)
    · exact Effect.satisfies_of_database shaped rfl
  | createTrigger target name trigger =>
    simp only [runStatement, step, Catalog.createTrigger_eq]
    split
    · exact Effect.satisfies_of_effectDatabase (shaped.append _)
    · exact Effect.satisfies_of_database shaped rfl
  | addColumn target column refuses =>
    simp only [runStatement]
    rcases step_addColumn_cases clock counters parameters target column refuses database with kept | ⟨table, value, found, _, eq⟩
    · exact Effect.satisfies_of_database shaped kept
    · refine Effect.satisfies_of_effectDatabase ?_
      show (effectDatabase _).RowsShaped
      rw [eq]
      exact shaped.extendColumn found column value
  | dropColumn position index stored =>
    exact runStatement_dropColumn_satisfies clock counters parameters position index stored shaped fun runs =>
      shaped.dropColumn runs
  | rewrite renamed =>
    exact runStatement_rewrite_satisfies clock counters parameters renamed shaped fun same => by
      rw [Database.renameWithSequence_eq]
      exact Database.editSequence_keeps rowsShapedLaws _ (shaped.of_outline same)
  | drop positions rules =>
    cases rules with
    | none =>
      simp only [runStatement, Option.map_none, StatementRun.withKeys, step]
      rw [Database.dropWithSequence_eq]
      exact Effect.satisfies_of_effectDatabase (Database.editSequence_keeps rowsShapedLaws _ (shaped.drop positions))
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      exact Effect.satisfies_of_effectDatabase
        (dropKeys_holds rowsShapedLaws rules clock positions shaped fun _ _ other => other.drop positions)
  | begin => exact Effect.satisfies_of_database shaped (runStatement_keeps_database clock counters parameters database _ (by simp))
  | commit => exact Effect.satisfies_of_database shaped (runStatement_keeps_database clock counters parameters database _ (by simp))
  | rollback => exact Effect.satisfies_of_database shaped (runStatement_keeps_database clock counters parameters database _ (by simp))
  | prepareError error =>
    exact Effect.satisfies_of_database shaped (runStatement_keeps_database clock counters parameters database _ (by simp))
  | query query subqueries =>
    exact Effect.satisfies_of_database shaped (runStatement_keeps_database clock counters parameters database _ (by simp))
  | setting setting on =>
    exact Effect.satisfies_of_database shaped (runStatement_keeps_database clock counters parameters database _ (by simp))
  | insert target rows returning subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase
        ((runStatement_plain_rowsOnly clock counters parameters _ database target (.inl ⟨rows, returning, subqueries, rfl⟩)).shaped shaped)
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database shaped rfl
      · exact rowsKeys_satisfies rowsShapedLaws rules clock target _ shaped _ _
  | update target assignments filter returning subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase
        ((runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inl ⟨assignments, filter, returning, subqueries, rfl⟩))).shaped shaped)
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database shaped rfl
      · exact rowsKeys_satisfies rowsShapedLaws rules _ target _ shaped _ _
  | upsert target rows clauses returning algorithm subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase
        ((runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inr (.inl ⟨rows, clauses, returning, algorithm, subqueries, rfl⟩)))).shaped shaped)
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database shaped rfl
      · exact rowsKeys_satisfies rowsShapedLaws rules clock target _ shaped _ _
  | insertSelect target cells query clauses returning algorithm subqueries rules =>
    cases rules with
    | none =>
      exact runStatement_insertSelect_none_satisfies clock counters parameters target cells query clauses returning algorithm subqueries shaped
        fun literals => Effect.satisfies_of_effectDatabase
          ((runStatement_plain_rowsOnly clock counters parameters _ database target
            (.inr (.inr (.inl ⟨literals, clauses, returning, algorithm, subqueries, rfl⟩)))).shaped shaped)
    | some rules =>
      exact runStatement_insertSelect_some_satisfies clock counters parameters target cells query clauses returning algorithm subqueries rules shaped
        fun _ _ _ plain conflict => rowsKeys_satisfies rowsShapedLaws rules clock target _ shaped plain conflict
  | delete target filter returning subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase
        ((runStatement_plain_rowsOnly clock counters parameters _ database target
          (.inr (.inr (.inr ⟨filter, returning, subqueries, rfl⟩)))).shaped shaped)
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database shaped rfl
      · exact rowsKeys_satisfies rowsShapedLaws rules _ target _ shaped _ _

end Belay.Sqlite.Model
