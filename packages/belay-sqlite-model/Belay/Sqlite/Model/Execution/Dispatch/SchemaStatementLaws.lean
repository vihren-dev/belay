module

public import Belay.Sqlite.Model.Catalog.TableMutationLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropShapeLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Ddl.DropColumnDatabaseLaws
import Belay.Sqlite.Model.Mutation.Ddl.OutlineDatabaseLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.SqlState

public import Belay.Sqlite.Model.Mutation.Ddl.SequenceChangeLaws

public section

set_option doc.verso true

/-! The run of a rename statement for the statement theorems. A rewrite of the catalog
({lit}`Resolved.Statement.rewrite`) either stores a catalog with the outline of the catalog
({lit}`Catalog.sameOutline`) and updates sequence ownership, or fails as {lit}`ExecutionError.unmodeled`
and keeps the database. So a fact about a database that a change of names keeps holds after the
statement, and a theorem about all statements needs one case for it. -/

namespace Belay.Sqlite.Model

/-- The contract of a rewrite that keeps the outline, for a proof about a rename that does not unfold
{name}`step`: the run succeeds, stores the catalog of the rewrite and updates sequence ownership, so the rows, the rowids
and the cells of application tables are unchanged. Proof sketch: the guard of {name}`step` holds. -/
theorem step_rewrite_of_keeps (clock : Int) (counters : Counters) (parameters : List Value) {renamed : Catalog}
    {database : Database} (kept : database.catalog.sameOutline renamed = true) :
    step clock counters parameters (.rewrite renamed) database = .ok (database.renameWithSequence renamed) := by
  simp [step, kept]

/-- The contract of a rewrite that does not keep the outline: the run fails as
{lit}`ExecutionError.unmodeled` and returns the database that it was given. Proof sketch: the guard of
{name}`step` fails. -/
theorem step_rewrite_of_not_keeps (clock : Int) (counters : Counters) (parameters : List Value) {renamed : Catalog}
    {database : Database} (rejected : database.catalog.sameOutline renamed = false) :
    step clock counters parameters (.rewrite renamed) database = .error (.unmodeled, database) := by
  simp [step, rejected]

/-- What a successful run of a rewrite tells: the catalog is the one of the rewrite, the result includes any change of sequence ownership, and the catalog of the rewrite has the outline of the old one. Proof
sketch: case split on the guard of {name}`step`; the rejected case is an error. -/
theorem step_rewrite_ok (clock : Int) (counters : Counters) (parameters : List Value) {renamed : Catalog}
    {database after : Database} (ran : step clock counters parameters (.rewrite renamed) database = .ok after) :
    after.catalog = renamed ∧ after = database.renameWithSequence renamed ∧ database.catalog.sameOutline renamed = true := by
  cases kept : database.catalog.sameOutline renamed
  · simp [step, kept] at ran
  · simp [step, kept] at ran
    subst ran
    exact ⟨by rw [Database.renameWithSequence_eq, Database.editSequence_catalog], rfl, rfl⟩

/-- For every clock value, counters, parameters, catalog, property and database: if the database
has the property, and the database with the catalog has it when the catalog has the outline of the
catalog of the database, the effect of
{name}`runStatement` for the rewrite satisfies the property ({name}`Effect.Satisfies`). A fact that also needs
the same selected parents ({name}`Catalog.selectedParents`) takes them as a premise of the property. Proof sketch:
the run is {name}`step`, which stores the catalog when {name}`Catalog.sameOutline` and else fails
with the input database. Success and {lit}`constraintFail` need the property. Every other error,
including the rejection as {lit}`ExecutionError.unmodeled`, puts no obligation on the database. -/
theorem runStatement_rewrite_satisfies (clock : Int) (counters : Counters) (parameters : List Value)
    (renamed : Catalog) {database : Database} {property : Database → Prop} (kept : property database)
    (stored : renamed.outline = database.catalog.outline → property (database.renameWithSequence renamed)) :
    (runStatement clock counters parameters (.rewrite renamed) database).effect.Satisfies property := by
  simp only [runStatement, step]
  split
  · rename_i same
    exact Effect.satisfies_of_effectDatabase (stored (Catalog.sameOutline_eq same))
  · exact Effect.satisfies_of_database kept rfl

/-- For every {name}`TableAtom` whose invariant on all tables survives checked
row writes, a rewrite preserves the invariant on a database that has it.
Proof sketch: use {name}`runStatement_rewrite_satisfies` and
{name}`Database.EveryTable.of_outline` with the atom's renaming fact.
Use the write laws for the sequence edit. Success and {lit}`constraintFail` need the atom, and every
other error, including the rejection as {lit}`ExecutionError.unmodeled`, puts no obligation on the
database. -/
theorem runStatement_rewrite_tableAtom {atom : Table → Prop} (tableAtom : TableAtom atom)
    (laws : WriteLaws fun db => db.EachTable atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (renamed : Catalog) {database : Database}
    (every : database.EachTable atom) :
    (runStatement clock counters parameters (.rewrite renamed) database).effect.Satisfies
      fun after => after.EachTable atom :=
  runStatement_rewrite_satisfies clock counters parameters renamed every fun same => by
    rw [Database.renameWithSequence_eq]
    apply Database.editSequence_keeps laws
    exact Database.EveryTable.of_outline (fun _ first second rows shapes holds => tableAtom.renamed first second holds rows shapes)
      every same

/-! The run of a DROP COLUMN statement for the statement theorems (ADR 0019, D4). The statement
({lit}`Resolved.Statement.dropColumn`) either drops the cells of the column and stores the catalog of the
statement, when {lit}`Database.runsDropColumn` holds, or fails as {lit}`ExecutionError.unmodeled` and keeps
the database. A theorem about all statements needs one case for it, and these contracts give it without
unfolding {lit}`step`. -/

/-- The contract of a DROP COLUMN that the model does not run: it fails as {lit}`ExecutionError.unmodeled` and
returns the database that it was given. Proof sketch: the guard of {name}`step` fails. -/
theorem step_dropColumn_of_not_runs (clock : Int) (counters : Counters) (parameters : List Value)
    {database : Database} {position index : Nat} {stored : Catalog}
    (rejected : database.runsDropColumn position index stored = false) :
    step clock counters parameters (.dropColumn position index stored) database = .error (.unmodeled, database) := by
  simp [step, rejected]

/-- What a successful run of a DROP COLUMN tells: the model ran it ({name}`Database.runsDropColumn`), and the result
is {name}`Database.dropColumn`. Proof sketch: case split on the guard of {name}`step`. -/
theorem step_dropColumn_ok (clock : Int) (counters : Counters) (parameters : List Value)
    {database after : Database} {position index : Nat} {stored : Catalog}
    (ran : step clock counters parameters (.dropColumn position index stored) database = .ok after) :
    database.runsDropColumn position index stored = true ∧ after = database.dropColumn position index stored := by
  cases runs : database.runsDropColumn position index stored
  · simp [step, runs] at ran
  · simp [step, runs] at ran
    exact ⟨rfl, ran.symm⟩

/-- The contract of a DROP COLUMN that the model runs: the run succeeds and the result is the database without the
cells of the column and with the stored catalog. Proof sketch: the guard of {name}`step` holds. -/
theorem step_dropColumn_of_runs (clock : Int) (counters : Counters) (parameters : List Value)
    {database : Database} {position index : Nat} {stored : Catalog}
    (runs : database.runsDropColumn position index stored = true) :
    step clock counters parameters (.dropColumn position index stored) database =
      .ok (database.dropColumn position index stored) := by
  simp [step, runs]

/-- For every clock value, counters, parameters, position, index, catalog, property and database: if the database has
the property, and the database after the drop has it whenever the model runs the drop, the effect of
{name}`runStatement` for the DROP COLUMN satisfies the property ({name}`Effect.Satisfies`). Proof sketch: the run is
{name}`step`, which stores the dropped database when {name}`Database.runsDropColumn` and else fails with the input
database. Success and {lit}`constraintFail` need the property. Every other error, including the rejection as
{lit}`ExecutionError.unmodeled`, puts no obligation on the database. -/
theorem runStatement_dropColumn_satisfies (clock : Int) (counters : Counters) (parameters : List Value)
    (position index : Nat) (stored : Catalog) {database : Database} {property : Database → Prop}
    (kept : property database)
    (after : database.runsDropColumn position index stored = true → property (database.dropColumn position index stored)) :
    (runStatement clock counters parameters (.dropColumn position index stored) database).effect.Satisfies property := by
  simp only [runStatement, step]
  split
  · rename_i runs
    exact Effect.satisfies_of_effectDatabase (after runs)
  · exact Effect.satisfies_of_database kept rfl

/-- For every property of a table that a drop keeps, and every database whose tables have it: the effect of a DROP
COLUMN satisfies "every table has the property". The property must hold again for the table without the column
when the table can lose it, and for a table with the same rows and a shape that differs only in names, which the
stored catalog gives. Proof sketch: {name}`runStatement_dropColumn_satisfies`; the database with the catalog after
the drop has the property in the table without the column ({name}`Database.EveryTable.dropColumn`), and the stored
catalog has its outline ({name}`Database.EveryTable.of_outline`). -/
theorem runStatement_dropColumn_eachTable {atom : Table → Prop}
    (dropped : ∀ table index, atom table → table.shape.DropsCleanly index → atom (table.dropColumn index))
    (renamed : ∀ table other, atom table → other.rows = table.rows →
      table.shape.blankNames = other.shape.blankNames → atom other)
    (clock : Int) (counters : Counters) (parameters : List Value) (position index : Nat) (stored : Catalog)
    {database : Database} (every : database.EachTable atom) :
    (runStatement clock counters parameters (.dropColumn position index stored) database).effect.Satisfies
      fun after => after.EachTable atom :=
  runStatement_dropColumn_satisfies clock counters parameters position index stored every fun runs => by
    obtain ⟨⟨shape, shapeFound, clean, _⟩, outline, _⟩ := Database.runsDropColumn_spec runs
    have droppedEvery := Database.EveryTable.dropColumn (index := index) shapeFound every (fun _ _ _ holds => holds)
      fun table present holds => by
        have same : table.shape = shape := by
          simp only [Database.table_eq, shapeFound, Option.map_some, Option.some.injEq] at present
          rw [← present]
        exact dropped table index holds (same ▸ clean)
    rw [Database.dropColumn_with_catalog database position index stored (database.catalog.dropColumn position index)]
    exact Database.EveryTable.of_outline (fun _ first second rows shapes holds => renamed first second holds rows shapes)
      droppedEvery (renamed := stored) (by rwa [Database.dropColumn_catalog])

end Belay.Sqlite.Model
