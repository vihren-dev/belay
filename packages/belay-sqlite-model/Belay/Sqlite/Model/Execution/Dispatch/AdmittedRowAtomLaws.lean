module

import Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
public import Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws
public import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
public import Belay.Sqlite.Model.Mutation.Writes.UpsertConstraintLaws
import Belay.Sqlite.Model.Mutation.Ddl.DerivedColumnTableLaws
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnValidLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedCatalogLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedUpsertAtomsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedWriteReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyEngineLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowLocalInvariantLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The shared complete statement dispatch for row-local constraints and the five admitted
table atoms. Each caller supplies only the independent write, INSERT-query and column-add facts. For a {lit}`TableAtom` the
statements that write no row, CREATE, DROP and DELETE keep the atom without further facts. ADD COLUMN
and the three forms that compute a row without rules (INSERT, UPDATE and upsert) need a fact of the
atom, so the skeleton takes them as hypotheses and each atom gives them. A statement with rules is
a write of the row engine, which keeps the atom with the laws of {lit}`WriteLaws` (the engine checks
every row that it writes, owner decision M of the status file, finding 16). -/

namespace Belay.Sqlite.Model

variable {sourceImage : Database}

/-- For every read image, {name}`TableAtom`, clock value, counters, parameter list, resolved statement and
database: if
* the atom has the laws of {name}`WriteLaws` ({lit}`laws`);
* every table of the database has the atom;
* the ADD COLUMN fact holds: if the statement is ADD COLUMN at a target with a column, the database
  has a table at the target, and a value is an added cell of the table and the column
  ({name}`AddedCell`), then the table with the column and the value appended has the atom;
* the row fact holds: if the statement is an INSERT, UPDATE or upsert without rules, the effect of
  {name}`runStatement` satisfies "every table has the atom";
* the select fact holds: if the statement is an INSERT from a query without rules, the effect of
  {name}`runStatement` satisfies "every table has the atom";

then the effect of {name}`runStatement` satisfies "every table has the atom"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have it, and any other error requires nothing. The theorem
covers every form of {name}`Resolved.Statement`. Proof sketch: a case for each form; CREATE, and DROP and
DELETE without rules, use the frame facts of the atom ({name}`runStatement_create_tableAtom`,
{name}`runStatement_drop_rowLocal`, {name}`runStatement_delete_tableAtom`), RENAME is
{name}`runStatement_rewrite_tableAtom`, a statement without writes keeps the
database, ADD COLUMN is {name}`runStatement_addColumn_rowLocal`, and a write with rules is a write of the
row engine ({name}`rowsKeys_satisfies`, {name}`dropKeys_holds`).
The ADD COLUMN premise covers either value of the refusal flag. -/
theorem runStatement_tableAtom {atom : Table → Prop} (tableAtom : TableAtom atom)
    (laws : WriteLaws fun database => database.EachTable atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (statement : Resolved.Statement) {database : Database}
    (every : database.EachTable atom)
    (addColumn : ∀ target column refuses table value, statement = .addColumn target column refuses →
      database.table target = some table → AddedCell table column value → atom (table.extendColumns [(column, value)]))
    (selects : (∃ target cells query clauses returning algorithm subqueries,
        statement = .insertSelect target cells query clauses returning algorithm subqueries none) →
      (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies fun after => after.EachTable atom)
    (writes : ((∃ target rows returning subqueries, statement = .insert target rows returning subqueries none) ∨
      (∃ target assignments filter returning subqueries,
        statement = .update target assignments filter returning subqueries none) ∨
      (∃ target rows clauses returning algorithm subqueries,
        statement = .upsert target rows clauses returning algorithm subqueries none)) →
      (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies fun after => after.EachTable atom) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies fun after => after.EachTable atom := by
  cases statement with
  | createTableAs target name shape _ _ _ =>
    exact materialized_own fun _ copy => copy.preserve laws (copy.created
      (runStatement_create_tableAtom tableAtom clock counters parameters _ every (.inl ⟨target, name, shape, rfl⟩)))
  | createTable target name shape =>
    exact runStatement_create_tableAtom tableAtom clock counters parameters _ every (.inl ⟨target, name, shape, rfl⟩)
  | createIndex target name index =>
    exact runStatement_create_tableAtom tableAtom clock counters parameters _ every
      (.inr (.inl ⟨target, name, index, rfl⟩))
  | createView target name view =>
    exact runStatement_create_tableAtom tableAtom clock counters parameters _ every
      (.inr (.inr (.inr ⟨target, name, view, rfl⟩)))
  | createTrigger target name trigger =>
    exact runStatement_create_tableAtom tableAtom clock counters parameters _ every
      (.inr (.inr (.inl ⟨target, name, trigger, rfl⟩)))
  | addColumn target column refuses =>
    exact runStatement_addColumn_rowLocal clock counters parameters target column refuses every
      fun table value found added => addColumn target column refuses table value rfl found added
  | dropColumn position index stored =>
    exact runStatement_dropColumn_eachTable tableAtom.dropped tableAtom.renamed clock counters parameters position index stored every
  | rewrite renamed => exact runStatement_rewrite_tableAtom tableAtom laws clock counters parameters renamed every
  | drop positions rules =>
    cases rules with
    | none => exact runStatement_drop_rowLocal laws clock counters parameters positions every
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      exact Effect.satisfies_of_effectDatabase
        (dropKeys_holds laws rules clock positions every
          fun _ _ kept => Database.EachTable.drop (atom := atom) kept positions)
  | begin => exact runStatement_writesNone_rowLocal clock counters parameters every _ (by simp)
  | commit => exact runStatement_writesNone_rowLocal clock counters parameters every _ (by simp)
  | rollback => exact runStatement_writesNone_rowLocal clock counters parameters every _ (by simp)
  | prepareError error => exact runStatement_writesNone_rowLocal clock counters parameters every _ (by simp)
  | query query subqueries => exact runStatement_writesNone_rowLocal clock counters parameters every _ (by simp)
  | setting setting on => exact runStatement_writesNone_rowLocal clock counters parameters every _ (by simp)
  | insert target rows returning subqueries rules =>
    cases rules with
    | none => exact writes (.inl ⟨target, rows, returning, subqueries, rfl⟩)
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database every rfl
      · exact rowsKeys_satisfies laws rules clock target _ every _ _
  | update target assignments filter returning subqueries rules =>
    cases rules with
    | none => exact writes (.inr (.inl ⟨target, assignments, filter, returning, subqueries, rfl⟩))
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database every rfl
      · exact rowsKeys_satisfies laws rules _ target _ every _ _
  | upsert target rows clauses returning algorithm subqueries rules =>
    cases rules with
    | none => exact writes (.inr (.inr ⟨target, rows, clauses, returning, algorithm, subqueries, rfl⟩))
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database every rfl
      · exact rowsKeys_satisfies laws rules clock target _ every _ _
  | insertSelect target cells query clauses returning algorithm subqueries rules =>
    cases rules with
    | none => exact selects ⟨target, cells, query, clauses, returning, algorithm, subqueries, rfl⟩
    | some rules =>
      exact runStatement_insertSelect_some_satisfies clock counters parameters target cells query clauses returning algorithm
        subqueries rules every fun _ _ _ plain conflict => rowsKeys_satisfies laws rules clock target _ every plain conflict
  | delete target filter returning subqueries rules =>
    cases rules with
    | none => exact runStatement_delete_tableAtom tableAtom clock counters parameters target filter returning subqueries every
    | some rules =>
      simp only [runStatement, Option.map_some, StatementRun.withKeys]
      split
      · exact Effect.satisfies_of_database every rfl
      · exact rowsKeys_satisfies laws rules _ target _ every _ _

/-! The statement theorem of the atom "rowids distinct" (ADR 0022, D3, slice 4). The write of a table
checks {lit}`LiteralData.rowidsDistinct` before it stores the table, so the theorem needs no support check
and no other atom. -/

/-- For every read image, clock value, counters, parameter list, resolved statement and database: if the database
satisfies "rowids distinct" ({name}`Database.RowidsDistinct`), the effect of {name}`runStatement`
satisfies it ({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have distinct rowids in every table, and any other error requires
nothing. The theorem has no condition on the connection, on the support check ({name}`StatementRun.ready`)
or on other atoms, and it covers every form of {name}`Resolved.Statement`. Proof sketch: apply {name}`runStatement_tableAtom` with
{name}`Table.rowidsDistinctAtom` and {name}`rowidsDistinctFacts`. Appending columns preserves
rowids, and the existing plain-write and INSERT-query facts discharge the other premises -/
theorem runStatement_rowidsDistinct (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) {database : Database} (distinct : database.RowidsDistinct) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.RowidsDistinct := by
  apply runStatement_tableAtom Table.rowidsDistinctAtom rowidsDistinctFacts.laws
    clock counters parameters statement distinct
  · intro target column refuses table value _ found _
    exact Table.RowidsDistinct.extendColumns ((database.EveryTable_iff _).mp distinct target table found) [(column, value)]
  · rintro ⟨target, cells, query, clauses, returning, algorithm, subqueries, rfl⟩
    exact runStatement_insertSelect_none_satisfies clock counters parameters target cells query clauses
      returning algorithm subqueries distinct fun literals =>
        runStatement_upsert_rowidsDistinct clock counters parameters target literals clauses returning
          algorithm subqueries distinct
  · rintro (⟨target, rows, returning, subqueries, rfl⟩ |
      ⟨target, assignments, filter, returning, subqueries, rfl⟩ |
      ⟨target, rows, clauses, returning, algorithm, subqueries, rfl⟩)
    · exact runStatement_insert_rowidsDistinct clock counters parameters
        target rows returning subqueries distinct
    · exact runStatement_update_rowidsDistinct clock counters parameters
        target assignments filter returning subqueries distinct
    · exact runStatement_upsert_rowidsDistinct clock counters parameters
        target rows clauses returning algorithm subqueries distinct

/-! The statement theorems of the atoms "rowids in range" and "rows wide" (ADR 0022, D3, slice 4).
Both depend on the support check: the INSERT reads the rowid and the width from the rows that it
writes, and the check says what they are ({lit}`StatementRun.ready`). The theorems cover every form of a
statement, also with foreign key rules and trigger programs: the row engine checks every row that it
writes (owner decision M of the status file, finding 16). -/

/-- For every read image, clock value, counters, parameter list, resolved statement and database: if the database
satisfies "rowids in range" ({name}`Database.RowidsInRange`) and the run of the statement is ready
({name}`StatementRun.ready`), the effect of {name}`runStatement` satisfies "rowids in range"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have a valid rowid ({name}`validRowid`) in every row, and any other error requires nothing.
It assumes no other atom. Proof sketch: {name}`runStatement_tableAtom` with {name}`rowidsInRangeLaws`, the
rowids of ADD COLUMN ({name}`Table.RowidsInRange.extendColumns`) and the theorems of the three row forms
without rules. -/
theorem runStatement_rowidsInRange (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) {database : Database} (inRange : database.RowidsInRange)
    (ready : (runStatement clock counters parameters statement database none sourceImage).ready = true) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.RowidsInRange :=
  runStatement_tableAtom Table.rowidsInRangeAtom rowidsInRangeLaws clock counters parameters statement inRange
    (fun target _ _ table _ _ found _ => Table.RowidsInRange.extendColumns ((database.EveryTable_iff _).mp inRange target table found) _) (fun selects => by
      rcases selects with ⟨target, cells, query, clauses, returning, algorithm, subqueries, rfl⟩
      exact runStatement_insertSelect_none_satisfies_ready clock counters parameters target cells query clauses returning algorithm subqueries inRange ready fun literals readyUpsert =>
        runStatement_upsert_rowidsInRange clock counters parameters target literals clauses returning algorithm subqueries inRange readyUpsert)
    fun writes => by
      rcases writes with ⟨target, rows, returning, subqueries, rfl⟩ | ⟨target, assignments, filter, returning, subqueries, rfl⟩ |
        ⟨target, rows, clauses, returning, algorithm, subqueries, rfl⟩
      · exact runStatement_insert_rowidsInRange clock counters parameters target rows returning subqueries inRange ready
      · exact runStatement_update_rowidsInRange clock counters parameters target assignments filter returning subqueries
          inRange ready
      · exact runStatement_upsert_rowidsInRange clock counters parameters target rows clauses returning algorithm
          subqueries inRange ready

/-- For every read image, clock value, counters, parameter list, resolved statement and database: if the database
satisfies "rows wide" ({name}`Database.RowsWide`) and the run of the statement is ready
({name}`StatementRun.ready`), the effect of {name}`runStatement` satisfies "rows wide"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have a cell for each column in every row, and any other error
requires nothing. It assumes no other atom. Proof sketch: {name}`runStatement_tableAtom` with
{name}`rowsWideLaws`, the rows of ADD COLUMN ({name}`Table.RowsWide.extendColumns`) and the theorems of the
three row forms without rules. -/
theorem runStatement_rowsWide (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) {database : Database} (wide : database.RowsWide)
    (ready : (runStatement clock counters parameters statement database none sourceImage).ready = true) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.RowsWide :=
  runStatement_tableAtom Table.rowsWideAtom rowsWideLaws clock counters parameters statement wide
    (fun target _ _ table _ _ found _ => Table.RowsWide.extendColumns ((database.EveryTable_iff _).mp wide target table found) _) (fun selects => by
      rcases selects with ⟨target, cells, query, clauses, returning, algorithm, subqueries, rfl⟩
      exact runStatement_insertSelect_none_satisfies_ready clock counters parameters target cells query clauses returning algorithm subqueries wide ready fun literals readyUpsert =>
        runStatement_upsert_rowsWide clock counters parameters target literals clauses returning algorithm subqueries wide readyUpsert)
    fun writes => by
      rcases writes with ⟨target, rows, returning, subqueries, rfl⟩ | ⟨target, assignments, filter, returning, subqueries, rfl⟩ |
        ⟨target, rows, clauses, returning, algorithm, subqueries, rfl⟩
      · exact runStatement_insert_rowsWide clock counters parameters target rows returning subqueries wide ready
      · exact runStatement_update_rowsWide clock counters parameters target assignments filter returning subqueries wide
      · exact runStatement_upsert_rowsWide clock counters parameters target rows clauses returning algorithm subqueries
          wide ready

/-! The statement theorems of the atoms "rows stored" and "rows aliased" (ADR 0022, D3, slice 4).
ADD COLUMN needs the width of the rows for "rows stored" (the new cell is read by position), and both
atoms need a valid catalog or the support check for the rows that a write computes. The theorems cover
every form of a statement, also with foreign key rules and trigger programs: the row engine checks every
row that it writes (owner decision M of the status file, finding 16). -/

/-- For every read image, clock value, counters, parameter list, resolved statement and database: if the database
satisfies "rows stored" ({name}`Database.RowsStored`) and "rows wide" ({name}`Database.RowsWide`), the
run of the statement is ready ({name}`StatementRun.ready`), the effect of {name}`runStatement` satisfies "rows stored"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have every cell stored for its column, and any other error
requires nothing. It assumes no other atom. Proof sketch: {name}`runStatement_tableAtom` with
{name}`rowsStoredLaws`, the rows of ADD COLUMN ({name}`Table.RowsStored.extendColumns`, which reads the
width) and the theorems of the three row forms without rules. -/
theorem runStatement_rowsStored (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) {database : Database} (stored : database.RowsStored) (wide : database.RowsWide)
    (ready : (runStatement clock counters parameters statement database none sourceImage).ready = true) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.RowsStored :=
  runStatement_tableAtom Table.rowsStoredAtom rowsStoredLaws clock counters parameters statement stored
    (fun target _ _ table _ _ found _ => Table.RowsStored.extendColumns ((database.EveryTable_iff _).mp wide target table found)
      ((database.EveryTable_iff _).mp stored target table found) _) (fun selects => by
      rcases selects with ⟨target, cells, query, clauses, returning, algorithm, subqueries, rfl⟩
      exact runStatement_insertSelect_none_satisfies_ready clock counters parameters target cells query clauses returning algorithm subqueries stored ready fun literals readyUpsert =>
        runStatement_upsert_rowsStored clock counters parameters target literals clauses returning algorithm subqueries stored readyUpsert)
    fun writes => by
      rcases writes with ⟨target, rows, returning, subqueries, rfl⟩ | ⟨target, assignments, filter, returning, subqueries, rfl⟩ |
        ⟨target, rows, clauses, returning, algorithm, subqueries, rfl⟩
      · exact runStatement_insert_rowsStored clock counters parameters target rows returning subqueries stored ready
      · exact runStatement_update_rowsStored clock counters parameters target assignments filter returning subqueries stored
      · exact runStatement_upsert_rowsStored clock counters parameters target rows clauses returning algorithm subqueries
          stored ready

/-- For every read image, limits, clock value, counters, parameter list, resolved statement and database: if the
database satisfies "rows aliased" ({name}`Database.RowsAliased`), its catalog is valid under the limits
({name}`Catalog.Valid`) and the run of the statement is ready ({name}`StatementRun.ready`), the effect of {name}`runStatement` satisfies "rows
aliased" ({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have the rowid in the alias cell of every row of a table with a
rowid alias, and any other error requires nothing. Proof sketch: {name}`runStatement_tableAtom` with
{name}`rowsAliasedLaws`, the rows of ADD COLUMN ({name}`Table.RowsAliased.extendColumns`) and the theorems
of the three row forms without rules, which read the alias column from the valid catalog. -/
theorem runStatement_rowsAliased (limits : Limits) (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) {database : Database} (aliased : database.RowsAliased)
    (valid : database.catalog.Valid limits)
    (ready : (runStatement clock counters parameters statement database none sourceImage).ready = true) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.RowsAliased :=
  runStatement_tableAtom Table.rowsAliasedAtom rowsAliasedLaws clock counters parameters statement aliased
    (fun target _ _ table _ _ found _ => Table.RowsAliased.extendColumns ((database.EveryTable_iff _).mp aliased target table found) _) (fun selects => by
      rcases selects with ⟨target, cells, query, clauses, returning, algorithm, subqueries, rfl⟩
      exact runStatement_insertSelect_none_satisfies_ready clock counters parameters target cells query clauses returning algorithm subqueries aliased ready fun literals readyUpsert =>
        runStatement_upsert_rowsAliased limits clock counters parameters target literals clauses returning algorithm subqueries aliased valid readyUpsert)
    fun writes => by
      rcases writes with ⟨target, rows, returning, subqueries, rfl⟩ | ⟨target, assignments, filter, returning, subqueries, rfl⟩ |
        ⟨target, rows, clauses, returning, algorithm, subqueries, rfl⟩
      · exact runStatement_insert_rowsAliased limits clock counters parameters target rows returning subqueries aliased
          valid ready
      · exact runStatement_update_rowsAliased limits clock counters parameters target assignments filter returning
          subqueries aliased valid
      · exact runStatement_upsert_rowsAliased limits clock counters parameters target rows clauses returning algorithm
          subqueries aliased valid ready

/-! The statement theorem of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3,
slice 3), stated for every {lit}`RowLocalAtom` at once, for every constructor of
{lit}`Resolved.Statement`: the writes without rules are the theorems of part 1, the writes with
foreign key rules and trigger programs are writes of the row engine ({lit}`RowEngineWrites`), and
ADD COLUMN takes the condition of the atom as a hypothesis. {lit}`ValidAtomsStatement` gives the
three instances. -/

/-- The statement theorem for every atom. For every read image, atom, clock value, counters, parameter list, resolved
statement and database: if the atom is a {name}`RowLocalAtom`, every table of the database has it,
and, when the statement is ADD COLUMN at a target with a column, the table at the target with the
column and every added cell ({name}`AddedCell`) appended has the atom, the effect of
{name}`runStatement` satisfies "every table has the atom" ({name}`Effect.Satisfies`): the database
of a success and that of an error with {name}`ExecutionError.constraintFail` have it, and any other
error requires nothing. It has no condition on the connection, the support check or the clock.
Proof sketch: apply {name}`runStatement_tableAtom` to the inherited table frame evidence and
{name}`RowLocalAtom.facts`. The independent ADD COLUMN premise and the plain INSERT, UPDATE,
upsert and INSERT-query facts supply its remaining hypotheses. The shared theorem handles
all constructors, including rename, clean column drops and rule-bearing writes.
The ADD COLUMN premise covers either value of the refusal flag. -/
theorem runStatement_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (statement : Resolved.Statement) {database : Database}
    (every : database.EachTable atom)
    (appended : ∀ target column refuses, statement = .addColumn target column refuses → ∀ table value,
      database.table target = some table → AddedCell table column value →
        atom (table.extendColumns [(column, value)])) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies fun after => after.EachTable atom := by
  apply runStatement_tableAtom rowLocal.toTableAtom rowLocal.facts.laws
    clock counters parameters statement every
  · intro target column refuses table value same found added
    exact appended target column refuses same table value found added
  · rintro ⟨target, cells, query, clauses, returning, algorithm, subqueries, rfl⟩
    exact runStatement_insertSelect_none_satisfies clock counters parameters target cells query clauses
      returning algorithm subqueries every fun literals => Effect.satisfies_of_effectDatabase
        (runStatement_upsert_rowLocal rowLocal clock counters parameters target literals clauses returning
          algorithm subqueries every)
  · rintro (⟨target, rows, returning, subqueries, rfl⟩ |
      ⟨target, assignments, filter, returning, subqueries, rfl⟩ |
      ⟨target, rows, clauses, returning, algorithm, subqueries, rfl⟩)
    · exact runStatement_insert_rowLocal rowLocal clock counters parameters
        target rows returning subqueries every
    · exact runStatement_update_rowLocal rowLocal clock counters parameters
        target assignments filter returning subqueries every
    · exact Effect.satisfies_of_effectDatabase
        (runStatement_upsert_rowLocal rowLocal clock counters parameters
          target rows clauses returning algorithm subqueries every)

end Belay.Sqlite.Model
