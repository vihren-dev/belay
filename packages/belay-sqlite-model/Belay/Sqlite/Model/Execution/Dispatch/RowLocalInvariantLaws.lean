module

public import Belay.Sqlite.Model.Catalog.TableMutationLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
public import Belay.Sqlite.Model.Mutation.Writes.UpsertConstraintLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Resolution.Ddl.AddColumnLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedWriteReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueSchemaLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public import Belay.Sqlite.Model.Mutation.Ddl.SequenceChangeLaws

public section

set_option doc.verso true

/-! The laws of ADD COLUMN for the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3,
slice 3). ADD COLUMN appends a cell to each row of its table ({lit}`Database.extendColumn`). The step
fails for a NOT NULL column with a NULL default and for a row that fails a CHECK of the new column
on a table with rows. Every successful extension gives admissible stored cells ({lit}`AddedCell`). The task file of the
slice gives a counterexample for each condition below. {lit}`RowLocalAddColumnTheorems` proves the
three atoms from these laws. -/

namespace Belay.Sqlite.Model

variable {sourceImage : Database}

/-- Every read default of an ordinary column passing NOT NULL and CHECK qualifies as a
constant cell. Proof sketch: affinity preserves the read default and the strict test uses
that same value. -/
theorem AddedCell.constant {table : Table} {column : CatalogColumn} {value : Value}
    (ordinary : column.generated = none)
    (read : readDefaultValue column = .ok value) (required : column.notNull = true → value ≠ .null)
    (checks : ∀ row ∈ table.rows, ∀ check ∈ column.checks,
      LiteralData.checkHolds {row with values := row.values ++ [value]} check = true) :
    AddedCell table column (fun _ => value) := by
  refine ⟨by simp [ordinary, read], ?_⟩
  intro row member
  simp only [readDefaultValue_stored column value read, Row.appendValues_eq]
  exact ⟨required, strictDefaultFits_of_read read, checks row member⟩

/-- Whenever the scan for the declared generation succeeds, every existing row satisfies the
new constraints after affinity. Proof sketch: the scan visits every member ({name}`Table.scanRows_perm`) and found no failure, so
each of the three tests succeeded for that member. -/
theorem generatedFailure_none {table : Table} {column : CatalogColumn} {how : GeneratedColumn}
    (declared : column.generated = some how)
    (success : generatedFailure table column how = none) :
    AddedCell table column (addedGeneratedValue how) := by
  unfold generatedFailure at success
  split at success
  · contradiction
  rename_i allowed
  constructor
  · intro row member
    have virtual : how.stored = false := by
      simpa [List.ne_nil_of_mem member] using allowed
    simp [declared, virtual, addedGeneratedValue]
  rw [List.findSome?_eq_none_iff] at success
  intro row member
  have passed := success row (table.scanRows_perm.mem_iff.mpr member)
  dsimp only at passed ⊢
  split at passed
  · contradiction
  split at passed
  · contradiction
  split at passed
  · contradiction
  rename_i required fits checks
  refine ⟨?_, fun _ => by simpa using fits, by simpa using checks⟩
  intro flag same
  simp [flag, same] at required

/-- For every clock value, counters, parameter list, target, column and database: the database of the effect
of {name}`step` for ADD COLUMN is the database, or it is {name}`Database.extendColumn` with a value at
a target that holds a table, and the value is an added cell of the table ({name}`AddedCell`).
Proof sketch: case analysis of the steps of {name}`step`; a default that reads the clock succeeds
only on a table without rows, and the other successes passed the three checks.
It holds for either value of the flag {lit}`refuses`: a refused addition keeps the database. -/
theorem step_addColumn_cases (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat) (column : CatalogColumn) (refuses : Bool)
    (database : Database) :
    effectDatabase (step clock counters parameters (.addColumn target column refuses) database) = database ∨
      ∃ table value, database.table target = some table ∧ AddedCell table column value ∧
        effectDatabase (step clock counters parameters (.addColumn target column refuses) database) =
          database.extendColumn target column value := by
  cases found : database.table target with
  | none => left; simp [step, found, effectDatabase]
  | some table =>
    simp only [step, found]
    split
    · left; simp [effectDatabase]
    cases declared : column.generated with
    | some how =>
      simp only
      split
      · exact .inl rfl
      · rename_i success
        exact .inr ⟨table, _, rfl, generatedFailure_none declared success, rfl⟩
    | none =>
      simp only
      split
      · split
        · right
          rename_i empty
          exact ⟨table, fun _ => .null, rfl, AddedCell.empty (by simpa using empty) _ _, by rw [Database.addColumn_eq]; rfl⟩
        · left; simp [effectDatabase]
      · split
        · left; simp [effectDatabase]
        · rename_i value read
          split
          · left; simp [effectDatabase]
          · split
            · left; simp [effectDatabase]
            · rename_i nullDefault failing
              right
              by_cases empty : table.rows = []
              · exact ⟨table, fun _ => value, rfl, AddedCell.empty empty _ _, by simp [effectDatabase, Database.addColumn_eq]⟩
              refine ⟨table, fun _ => value, rfl, AddedCell.constant declared read (fun flagged same => nullDefault ?_) ?_, by simp [effectDatabase, Database.addColumn_eq]⟩
              · simp [flagged, same, empty]
              · intro row member check inChecks
                simp at failing
                exact failing row member check inChecks

/-! The theorems of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3, slice 3) for
ADD COLUMN. Each atom has the condition of {lit}`RowLocalAddColumn` for its own reading of the new
cell, and a table-level law, a database-level law, and the statement theorem. The conditions are
necessary: the examples of the slice ({lit}`RowLocalExamples`) show a database that satisfies the
atom before and not after ADD COLUMN, for each condition left out. -/

/-- For every atom, clock value, counters, parameter list, ADD COLUMN, column and database: if every table of
the database has the atom, and the atom holds for the table at the target with the column and
every added cell appended, the effect of {name}`runStatement` satisfies "every table has the atom"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have it, and any other error requires nothing. Proof
sketch: every error keeps the database, and a success is
{lit}`Database.extendColumn` of an added cell ({name}`step_addColumn_cases`), which
{name}`Database.EachTable.addColumn` handles.
It holds for either value of the flag {lit}`refuses`: a refused addition keeps the database. -/
theorem runStatement_addColumn_rowLocal {atom : Table → Prop} (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (column : CatalogColumn) (refuses : Bool) {database : Database} (every : database.EachTable atom)
    (appended : ∀ table value, database.table target = some table → AddedCell table column value →
      atom (table.extendColumns [(column, value)])) :
    (runStatement clock counters parameters (.addColumn target column refuses) database).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement]
  rcases step_addColumn_cases clock counters parameters target column refuses database with kept | ⟨table, value, found, added, eq⟩
  · exact Effect.satisfies_of_database every kept
  · refine Effect.satisfies_of_effectDatabase ?_
    show (effectDatabase _).EachTable atom
    rw [eq]
    exact every.addColumn target column value fun other present => by
      rw [found, Option.some.injEq] at present
      subst present
      exact appended table value found added

/-! The theorems of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3, slice 3),
stated for every {lit}`RowLocalAtom`, for CREATE TABLE, CREATE INDEX, CREATE TRIGGER, CREATE VIEW
and DROP without the row engine. CREATE appends objects with empty row lists.
DROP can also remove entries from the shared sequence table. The checked
write laws preserve the invariant during this edit. {lit}`ValidAtomsStatement` states them for each atom. -/

/-- For every atom whose invariant on all tables survives checked row writes,
clock value, counters, parameter list, DROP without foreign key rules and trigger
programs ({lean}`(none : Option Resolved.WriteRules)`) and database: if every table of the database
has the atom, the effect of {name}`runStatement` satisfies "every table has the atom"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have it, and any other error requires nothing. The atom
need not be a {name}`RowLocalAtom`. Proof sketch: unfold {name}`Database.dropWithSequence`.
Apply {name}`Database.EachTable.drop` to the surviving tables and
{name}`Database.editSequence_keeps` to the sequence edit. -/
theorem runStatement_drop_rowLocal {atom : Table → Prop} (laws : WriteLaws fun db => db.EachTable atom) (clock : Int) (counters : Counters) (parameters : List Value)
    (positions : List Nat) {database : Database} (every : database.EachTable atom) :
    (runStatement clock counters parameters (.drop positions none) database).effect.Satisfies fun after => after.EachTable atom := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys, step]
  rw [Database.dropWithSequence_eq]
  exact Effect.satisfies_of_effectDatabase (Database.editSequence_keeps laws _ (every.drop positions))

/-! The theorem of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3, slice 3),
stated for every {lit}`RowLocalAtom`, for an INSERT with {lit}`ON CONFLICT` clauses or a conflict
algorithm (upsert) without the row engine. Each row either keeps the table or stores a table that
passed {lit}`LiteralData.checkedRow` and has the catalog entry of the table, so every table that
the rows reach has the atom, also the table before a failed row, which a FAIL failure keeps. It
follows {lit}`KeysUniqueUpsert`. -/

/-- For every read image, atom, clock value, counters, parameter list, INSERT with {lit}`ON CONFLICT` clauses or a
conflict algorithm without foreign key rules and trigger programs
({lean}`(none : Option Resolved.WriteRules)`), and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, every table of the database of the
effect of {name}`runStatement` has it, on success and on every error, which is more than
{name}`Effect.Satisfies` asks. It assumes nothing about the support check. Proof sketch: the
statement stores the table of {name}`LiteralData.upsertSummary` at the target, which has the atom
and the entry of the target ({name}`LiteralData.upsertSummary_rowLocal`), with
{name}`Database.EachTable.setRows`. -/
theorem runStatement_upsert_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (rows : List (List Resolved.Cell))
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query) {database : Database}
    (every : database.EachTable atom) :
    (effectDatabase (runStatement clock counters parameters
      (.upsert target rows clauses returning algorithm subqueries none) database none sourceImage).effect).EachTable atom := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys]
  split
  · exact every
  · rename_i table found
    have summary := LiteralData.upsertSummary_rowLocal rowLocal
      (Resolved.statementContext clock counters parameters sourceImage subqueries)
      (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses
      (Resolved.rowsAt (Resolved.statementContext clock counters parameters sourceImage subqueries) table.shape.columns rows)
      ((Database.EveryTable_iff _ _).mp every target table found)
    dsimp only
    split
    · rename_i final written result
      rw [result] at summary
      obtain ⟨shape, holds⟩ := summary
      cases final
      subst shape
      exact every.setRows found holds
    · rename_i reason reached written result
      rw [result] at summary
      obtain ⟨shape, holds⟩ := summary
      cases reached
      subst shape
      exact every.setRows found holds

/-! The theorems of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3, slice 3),
stated for every {lit}`RowLocalAtom`, for plain INSERT, UPDATE and DELETE, the writes without the
row engine (no foreign keys checked and no trigger programs), and for the statements that write no
row: a query, a setting, a prepare error, BEGIN, COMMIT and ROLLBACK. {lit}`ValidAtomsStatement`
states them for each atom. -/

/-- For every read image, atom, clock value, counters, parameter list, database and statement that writes no row (a
query, a setting, a prepare error, BEGIN, COMMIT or ROLLBACK): if every table of the database has
the atom, the effect of {name}`runStatement` satisfies "every table has the atom"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have it, and any other error requires nothing. Proof sketch:
{name}`runStatement_keeps_database`. -/
theorem runStatement_writesNone_rowLocal {atom : Table → Prop} (clock : Int) (counters : Counters) (parameters : List Value)
    {database : Database} (every : database.EachTable atom) (statement : Resolved.Statement)
    (writesNone : (∃ query subqueries, statement = .query query subqueries) ∨ (∃ setting on, statement = .setting setting on) ∨
      (∃ error, statement = .prepareError error) ∨ statement = .begin ∨ statement = .commit ∨ statement = .rollback) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies fun after => after.EachTable atom :=
  Effect.satisfies_of_database every (runStatement_keeps_database clock counters parameters database statement writesNone)

/-! Effects of CREATE statements on properties that depend only on each table. -/

/-- For every atom, clock value, counters, parameter list, CREATE TABLE and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, the effect of {name}`runStatement`
satisfies "every table has the atom" ({name}`Effect.Satisfies`): the database of a success and that
of an error with {name}`ExecutionError.constraintFail` have it, and any other error requires
nothing. The new table has no rows. Proof
sketch: {name}`Database.EachTable.appendEmpty`; every error keeps the database. -/
theorem runStatement_createTable_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier) (shape : CatalogTable) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.createTable target name shape) database).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, step]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    simp only [Database.createTableWithSequence_eq, Database.createTable_eq, Catalog.createTable_eq]
    have first := every.appendEmpty rowLocal.toTableAtom fits.2 ⟨name, .table shape⟩
    split
    · exact Effect.satisfies_of_effectDatabase (first.appendEmpty rowLocal.toTableAtom (by simp [fits.2]) ⟨Catalog.sequenceName, .table Catalog.sequenceTable⟩)
    · exact Effect.satisfies_of_effectDatabase first
  · exact Effect.satisfies_of_database every rfl

/-- For every atom, clock value, counters, parameter list, CREATE VIEW and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, the effect of {name}`runStatement`
satisfies "every table has the atom" ({name}`Effect.Satisfies`): the database of a success and that
of an error with {name}`ExecutionError.constraintFail` have it, and any other error requires
nothing. A view has no rows. Proof sketch:
{name}`Database.EachTable.appendEmpty`; every error keeps the database. -/
theorem runStatement_createView_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier) (view : CatalogView) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.createView target name view) database).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, step, Catalog.createView_eq]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    exact Effect.satisfies_of_effectDatabase (every.appendEmpty rowLocal.toTableAtom fits.2 _)
  · exact Effect.satisfies_of_database every rfl

/-- For every atom, clock value, counters, parameter list, CREATE TRIGGER and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, the effect of {name}`runStatement`
satisfies "every table has the atom" ({name}`Effect.Satisfies`): the database of a success and that
of an error with {name}`ExecutionError.constraintFail` have it, and any other error requires
nothing. A trigger has no rows. Proof sketch:
{name}`Database.EachTable.appendEmpty`; every error keeps the database. -/
theorem runStatement_createTrigger_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier) (trigger : CatalogTrigger) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.createTrigger target name trigger) database).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, step, Catalog.createTrigger_eq]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    exact Effect.satisfies_of_effectDatabase (every.appendEmpty rowLocal.toTableAtom fits.2 _)
  · exact Effect.satisfies_of_database every rfl

/-- For every atom, clock value, counters, parameter list, CREATE INDEX and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, the effect of {name}`runStatement`
satisfies "every table has the atom" ({name}`Effect.Satisfies`): the database of a success and that
of an error with {name}`ExecutionError.constraintFail` have it, and any other error requires
nothing. An index has no rows and changes no table. Proof sketch:
{name}`Database.EachTable.appendEmpty`; every error keeps the database. -/
theorem runStatement_createIndex_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (name : Identifier) (index : CatalogIndex) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.createIndex target name index) database).effect.Satisfies
      fun after => after.EachTable atom := by
  simp only [runStatement, step, Catalog.createIndex_eq]
  split
  · rename_i fits
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    split
    · exact Effect.satisfies_of_database every rfl
    · split
      · exact Effect.satisfies_of_database every rfl
      · exact Effect.satisfies_of_effectDatabase (every.appendEmpty rowLocal.toTableAtom fits.2 _)
  · exact Effect.satisfies_of_database every rfl

/-- For every read image, atom, clock value, counters, parameter list, plain INSERT (no foreign key rules and no trigger
programs: {lean}`(none : Option Resolved.WriteRules)`) and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, the effect of {name}`runStatement`
satisfies "every table has the atom" ({name}`Effect.Satisfies`): the database of a success and that
of an error with {name}`ExecutionError.constraintFail` have it, and any other error requires
nothing. It assumes nothing about the support check. Proof sketch: {name}`runStatement_insert_atom` with the constraint implication of
{name}`RowLocalAtom.constraints`. -/
theorem runStatement_insert_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (rows : List (List Resolved.Cell))
    (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.insert target rows returning subqueries none) database none sourceImage).effect.Satisfies
      fun after => after.EachTable atom :=
  runStatement_insert_atom clock counters parameters target rows returning subqueries every
    fun _ _ passed => rowLocal.constraints _ _ (Bool.and_eq_true_iff.mp passed).1

/-- For every read image, atom, clock value, counters, parameter list, plain UPDATE (no foreign key rules and no trigger
programs) and database: if the atom is a {name}`RowLocalAtom` and every table of the database has
it, the effect of {name}`runStatement` satisfies "every table has the atom"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have it, and any other error requires nothing. It assumes
nothing
about the support check. Proof sketch: {name}`runStatement_update_atom` with the constraint implication of
{name}`RowLocalAtom.constraints`. -/
theorem runStatement_update_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (assignments : List (Nat × Resolved.Expr))
    (filter : Option Resolved.Expr) (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query)
    {database : Database} (every : database.EachTable atom) :
    (runStatement clock counters parameters (.update target assignments filter returning subqueries none) database none sourceImage).effect.Satisfies
      fun after => after.EachTable atom :=
  runStatement_update_atom clock counters parameters target assignments filter returning subqueries every
    fun _ _ _ passed => rowLocal.constraints _ _ (Bool.and_eq_true_iff.mp passed).1

/-- For every read image, atom, clock value, counters, parameter list, plain DELETE (no foreign key rules and no trigger
programs) and database: if the atom is a {name}`RowLocalAtom` and every table of the database has
it, the effect of {name}`runStatement` satisfies "every table has the atom"
({name}`Effect.Satisfies`): the database of a success and that of an error with
{name}`ExecutionError.constraintFail` have it, and any other error requires nothing. It assumes
nothing
about the support check. Proof sketch: DELETE stores a filter of the rows
({name}`LiteralData.deleted`), a sublist of the rows with the same entry ({name}`TableAtom.sublist`). -/
theorem runStatement_delete_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) (subqueries : List Resolved.Query) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.delete target filter returning subqueries none) database none sourceImage).effect.Satisfies
      fun after => after.EachTable atom :=
  runStatement_delete_tableAtom rowLocal.toTableAtom clock counters parameters target filter returning subqueries every

end Belay.Sqlite.Model
