module

public import Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws

public import Belay.Sqlite.Model.Catalog.DropKeyLaws
public import Belay.Sqlite.Model.Catalog.KeyReadLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Mutation.Ddl.StatementConditionLaws
public import Belay.Sqlite.Model.Mutation.Exec
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnValidLaws
import Belay.Sqlite.Model.Mutation.Ddl.OutlineDatabaseLaws
import Belay.Sqlite.Model.Mutation.Ddl.UniqueKeyLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.Frame.StatementKeepsLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

import Belay.Sqlite.Model.Mutation.Ddl.SequenceChangeLaws

import Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws

public section

set_option doc.verso true

/-! The theorem of the atom "keys unique" (ADR 0022, D3, slice 2) for ADD COLUMN. ADD COLUMN
appends a cell to each row of its table. The atom holds after it when each row has one cell for
each old column and each unique key of the table reads only the old columns: then each key has
the same value on a row before and after, and the keys of the catalog do not change. The task
file of the slice gives a counterexample for each of the two conditions. -/

namespace Belay.Sqlite.Model

variable {sourceImage : Database}

/-- For every clock value, counters, parameter list, ADD COLUMN and database: if the database satisfies
{name}`Database.KeysUnique` and meets the condition of ADD COLUMN at the target
({name}`Database.AddColumnCondition`), the effect of {name}`runStatement` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. It assumes nothing about the support check. Proof sketch: every error
keeps the database, and a success is {name}`Database.KeysUnique.addColumn`.
It holds for either value of the flag {lit}`refuses`: a refused addition keeps the database. -/
theorem runStatement_addColumn_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (column : CatalogColumn) (refuses : Bool) {database : Database} (unique : database.KeysUnique)
    (condition : database.AddColumnCondition target) :
    (runStatement clock counters parameters (.addColumn target column refuses) database).effect.Satisfies Database.KeysUnique := by
  simp only [runStatement, step, Database.addColumn_eq]
  repeat' split
  all_goals first
    | exact Effect.satisfies_of_effectDatabase (unique.addColumn condition _ _)
    | exact Effect.satisfies_of_database unique rfl

/-! The theorems of the atom "keys unique" (ADR 0022, D3, slice 2) for CREATE TABLE, CREATE
INDEX, CREATE VIEW and CREATE TRIGGER. Each appends one object to the catalog and an empty row list, so a
kept table keeps its rows, and the only new unique key of a kept table is the key of a new unique
index on it, which CREATE INDEX checks against the rows. -/

/-- For every clock value, counters, parameter list, CREATE TABLE and database: if the database satisfies
{name}`Database.KeysUnique`, the effect of {name}`runStatement` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. The new table has no rows. Proof sketch:
{name}`Database.KeysUnique.append` of a table entry, which is no index. -/
theorem runStatement_createTable_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier)
    (shape : CatalogTable) {database : Database} (unique : database.KeysUnique) :
    (runStatement clock counters parameters (.createTable target name shape) database).effect.Satisfies Database.KeysUnique := by
  simp only [runStatement, step]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    simp only [Database.createTableWithSequence_eq, Database.createTable_eq, Catalog.createTable_eq]
    have first := unique.append fits.2 ⟨name, .table shape⟩ fun _ _ entry => by cases entry
    split
    · exact Effect.satisfies_of_effectDatabase (first.append (by simp [fits.2]) ⟨Catalog.sequenceName, .table Catalog.sequenceTable⟩ fun _ _ entry => by cases entry)
    · exact Effect.satisfies_of_effectDatabase first
  · exact Effect.satisfies_of_database unique rfl

/-- For every clock value, counters, parameter list, CREATE VIEW and database: if the database
satisfies {name}`Database.KeysUnique`, the effect of {name}`runStatement` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. That is: if the effect succeeds, or fails with
{name}`ExecutionError.constraintFail`, its database has unique keys; an error with another reason
requires nothing. A view has no stored keys. Proof sketch:
{name}`Database.KeysUnique.append` of a view entry, which is no index. -/
theorem runStatement_createView_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier)
    (view : CatalogView) {database : Database} (unique : database.KeysUnique) :
    (runStatement clock counters parameters (.createView target name view) database).effect.Satisfies Database.KeysUnique := by
  simp only [runStatement, step, Catalog.createView_eq]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    exact Effect.satisfies_of_effectDatabase (unique.append fits.2 _ fun _ _ entry => by cases entry)
  · exact Effect.satisfies_of_database unique rfl

/-- For every clock value, counters, parameter list, CREATE TRIGGER and database: if the database
satisfies {name}`Database.KeysUnique`, the effect of {name}`runStatement` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. A trigger has no key. Proof sketch:
{name}`Database.KeysUnique.append` of a trigger entry, which is no index. -/
theorem runStatement_createTrigger_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier)
    (trigger : CatalogTrigger) {database : Database} (unique : database.KeysUnique) :
    (runStatement clock counters parameters (.createTrigger target name trigger) database).effect.Satisfies Database.KeysUnique := by
  simp only [runStatement, step, Catalog.createTrigger_eq]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    exact Effect.satisfies_of_effectDatabase (unique.append fits.2 _ fun _ _ entry => by cases entry)
  · exact Effect.satisfies_of_database unique rfl

/-- For every clock value, counters, parameter list, CREATE INDEX and database: if the database satisfies
{name}`Database.KeysUnique`, the effect of {name}`runStatement` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. A unique index is created only when no two rows of its table conflict
on its key ({name}`LiteralData.uniqueRows`). Proof sketch: {name}`Database.KeysUnique.append`,
with {name}`uniqueRows_iff` for the key of the new index. -/
theorem runStatement_createIndex_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier)
    (index : CatalogIndex) {database : Database} (unique : database.KeysUnique) :
    (runStatement clock counters parameters (.createIndex target name index) database).effect.Satisfies Database.KeysUnique := by
  simp only [runStatement, step, Catalog.createIndex_eq]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    split
    · exact Effect.satisfies_of_database unique rfl
    · rename_i table found
      split
      · exact Effect.satisfies_of_database unique rfl
      · rename_i passes
        refine Effect.satisfies_of_effectDatabase (unique.append fits.2 _ fun same other entry isUnique present => ?_)
        cases entry
        rw [found, Option.some.injEq] at present
        subst present
        simp only [isUnique, Bool.true_and, Bool.not_eq_true'] at passes
        exact (uniqueRows_iff _ _).mp (by simpa using passes)
  · exact Effect.satisfies_of_database unique rfl

/-! The theorem of the atom "keys unique" (ADR 0022, D3, slice 2) for DROP TABLE and DROP INDEX
without the row engine. A drop keeps the other objects with their rows and renumbers them
({lit}`keptBelow`). A kept table keeps its keys when no unique index that the drop keeps is on a
table that it drops: otherwise the index would name the next kept position, as the task file's
counterexample shows. -/

/-- For every clock value, counters, parameter list, DROP without foreign key rules and trigger programs
({lean}`(none : Option Resolved.WriteRules)`) and database: if the database satisfies
{name}`Database.KeysUnique` and its catalog meets the condition of DROP at the positions
({name}`Catalog.DropCondition`), the effect of {name}`runStatement` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. Proof sketch: the effect is the database after
{name}`Database.drop` ({name}`Database.KeysUnique.drop`). -/
theorem runStatement_drop_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (positions : List Nat)
    {database : Database} (unique : database.KeysUnique) (condition : database.catalog.DropCondition positions) :
    (runStatement clock counters parameters (.drop positions none) database).effect.Satisfies Database.KeysUnique := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys, step]
  rw [Database.dropWithSequence_eq]
  apply Effect.satisfies_of_effectDatabase
  exact (Database.keysUnique_iff_every _).mpr (Database.editSequence_keeps keysUniqueFacts.laws _
    ((Database.keysUnique_iff_every _).mp (unique.drop condition)))

/-- For every rules, clock value, target, work, database, flag and algorithm: if the database
satisfies {name}`Database.KeysUnique`, the effect of {name}`rowsKeys` satisfies
{name}`Effect.Satisfies` for {name}`Database.KeysUnique`. Proof sketch: {name}`rowsKeys_keysUnique`. -/
theorem rowsKeys_effect_keysUnique (rules : Resolved.WriteRules) (clock : Int) (target : Nat) (work : RowWork)
    {database : Database} (unique : database.KeysUnique) (plain : Bool) (algorithm : Option ConflictAlgorithm) :
    (rowsKeys rules clock target work database plain algorithm).effect.Satisfies Database.KeysUnique :=
  Effect.satisfies_of_effectDatabase (rowsKeys_keysUnique rules clock target work unique plain algorithm)

/-! The statement theorem of the atom "keys unique" (ADR 0022, D3, slice 2): every resolved
statement keeps {lit}`Database.KeysUnique` on the databases that a run keeps from its effect,
when it meets its condition ({lit}`Resolved.Statement.KeysCondition`). It covers the writes with
and without foreign keys and trigger programs, and has no hypothesis on the support check. -/

/-- Installing checked CTAS rows preserves unique keys. Proof sketch:
ordinary CREATE preserves them for the empty table and the write law
applies to the checked installation. -/
theorem Materialized.keysUnique {database db : Database} {target : Nat} {name : Identifier}
    {shape : CatalogTable} (copy : Materialized database target name shape db)
    (unique : database.KeysUnique) : db.KeysUnique :=
  (Database.keysUnique_iff_every _).mpr (copy.preserve keysUniqueFacts.laws
    ((Database.keysUnique_iff_every _).mp (copy.created
      (runStatement_createTable_keysUnique 0 {} [] target name shape unique))))

/-- The statement theorem. For every read image, clock value, counters, parameter list, resolved statement and
database: if the database satisfies {name}`Database.KeysUnique` and the statement meets its
condition on the database ({name}`Resolved.Statement.KeysCondition`), the effect of
{name}`runStatement` satisfies {name}`Effect.Satisfies` for {name}`Database.KeysUnique`: the database of a success, and the
database that an error with {name}`ExecutionError.constraintFail` carries, satisfy
{name}`Database.KeysUnique`. It assumes nothing about the connection or the support check
({lit}`ready`). Proof sketch: a case for each statement form; a write without rules is the
theorem of its form, a write with rules is a write of the row engine
({name}`rowsKeys_keysUnique`, {name}`dropKeys_keysUnique`), and a missing table keeps the
database. -/
theorem runStatement_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
    {database : Database} (unique : database.KeysUnique) (condition : statement.KeysCondition database) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.KeysUnique := by
  cases statement with
  | createTableAs => exact materialized_own fun _ copy => copy.keysUnique unique
  | createTable target name shape => exact runStatement_createTable_keysUnique clock counters parameters target name shape unique
  | createIndex target name index => exact runStatement_createIndex_keysUnique clock counters parameters target name index unique
  | createView target name view =>
    exact runStatement_createView_keysUnique clock counters parameters target name view unique
  | createTrigger target name trigger =>
    exact runStatement_createTrigger_keysUnique clock counters parameters target name trigger unique
  | addColumn target column refuses => exact runStatement_addColumn_keysUnique clock counters parameters target column refuses unique condition.addColumn
  | dropColumn position index stored =>
    exact runStatement_dropColumn_satisfies clock counters parameters position index stored unique fun runs =>
      Database.KeysUnique.dropColumn unique runs
  | rewrite renamed =>
    exact runStatement_rewrite_satisfies clock counters parameters renamed unique fun same => by
      rw [Database.renameWithSequence_eq]
      exact (Database.keysUnique_iff_every _).mpr (Database.editSequence_keeps keysUniqueFacts.laws _
        ((Database.keysUnique_iff_every _).mp (Database.KeysUnique.of_outline unique same)))
  | drop positions rules =>
    cases rules with
    | none => exact runStatement_drop_keysUnique clock counters parameters positions unique condition.drop
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      exact Effect.satisfies_of_effectDatabase (dropKeys_keysUnique rules clock positions unique condition.drop)
  | begin => exact runStatement_writesNone_keysUnique clock counters parameters unique _ (by simp)
  | commit => exact runStatement_writesNone_keysUnique clock counters parameters unique _ (by simp)
  | rollback => exact runStatement_writesNone_keysUnique clock counters parameters unique _ (by simp)
  | prepareError error => exact runStatement_writesNone_keysUnique clock counters parameters unique _ (by simp)
  | query query subqueries => exact runStatement_writesNone_keysUnique clock counters parameters unique _ (by simp)
  | setting setting on => exact runStatement_writesNone_keysUnique clock counters parameters unique _ (by simp)
  | insert target rows returning subqueries rules =>
    cases rules with
    | none => exact runStatement_insert_keysUnique clock counters parameters target rows returning subqueries unique
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database unique rfl
      · exact rowsKeys_effect_keysUnique rules clock target _ unique _ _
  | update target assignments filter returning subqueries rules =>
    cases rules with
    | none => exact runStatement_update_keysUnique clock counters parameters target assignments filter returning subqueries unique
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database unique rfl
      · exact rowsKeys_effect_keysUnique rules _ target _ unique _ _
  | upsert target rows clauses returning algorithm subqueries rules =>
    cases rules with
    | none =>
      exact Effect.satisfies_of_effectDatabase
        (runStatement_upsert_keysUnique clock counters parameters target rows clauses returning algorithm subqueries unique)
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database unique rfl
      · exact rowsKeys_effect_keysUnique rules clock target _ unique _ _
  | insertSelect target cells query clauses returning algorithm subqueries rules =>
    cases rules with
    | none =>
      exact runStatement_insertSelect_none_satisfies clock counters parameters target cells query clauses returning algorithm subqueries unique
        fun literals => Effect.satisfies_of_effectDatabase
          (runStatement_upsert_keysUnique clock counters parameters target literals clauses returning algorithm subqueries unique)
    | some rules =>
      exact runStatement_insertSelect_some_satisfies clock counters parameters target cells query clauses returning algorithm subqueries rules unique
        fun _ _ _ plain conflict => rowsKeys_effect_keysUnique rules clock target _ unique plain conflict
  | delete target filter returning subqueries rules =>
    cases rules with
    | none => exact runStatement_delete_keysUnique clock counters parameters target filter returning subqueries unique
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database unique rfl
      · exact rowsKeys_effect_keysUnique rules _ target _ unique _ _

/-! Unique-key preservation evidence for generic run laws. Each reached statement meets
its run condition; a transaction's saved database also satisfies the invariant.
{lit}`KeysUniqueRunExamples` shows why the CREATE INDEX condition is necessary. -/

/-- The statement theorem of "keys unique" in the form of {name}`StatementKeeps`, for the run
condition of a statement. For every clock value, counters, parameter list, resolved statement and database:
if the database satisfies {name}`Database.KeysUnique` and the statement meets its run condition
({name}`Resolved.Statement.RunCondition`) on the database, the effect of {name}`runStatement`
satisfies {name}`Database.KeysUnique` ({name}`Effect.Satisfies`): the database of a success, and
the database that an error with {name}`ExecutionError.constraintFail` carries, satisfy it. An error
with any other reason requires nothing. Proof sketch: {name}`runStatement_keysUnique` with
{name}`Resolved.Statement.keysCondition_of_runCondition`. -/
theorem keysUnique_statementKeeps :
    StatementKeeps Database.KeysUnique fun _ _ _ statement database => statement.RunCondition database :=
  StatementKeeps.ofOwnRun (fun clock counters parameters statement _ unique condition =>
    runStatement_keysUnique clock counters parameters statement unique
      (Resolved.Statement.keysCondition_of_runCondition condition))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Resolved.Statement.runCondition_upsert)

    (fun _ _ _ _ _ _ _ _ _ _ held _ _ member => materialized_satisfies member fun _ copy => copy.keysUnique held)

end Belay.Sqlite.Model
