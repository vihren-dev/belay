module

public import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyDdlConditions
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowLocalInvariantLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every clock value, counters, parameter list, target, column and database: if the statement
refuses a populated table ({name}`Resolved.Statement.addColumn` with the flag set), and the database
has a table with at least one row at the target, the database of the effect of {name}`step` is the
database. Proof sketch: the refusal is the first check of the step for a table at the target. -/
theorem step_addColumn_refused_populated (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (column : CatalogColumn) (database : Database) {table : Table}
    (found : database.table target = some table) (populated : table.rows ≠ []) :
    effectDatabase (step clock counters parameters (.addColumn target column true) database) = database := by
  simp [step, found, effectDatabase, populated]

/-- For every clock value, counters, parameter list, target, column, flag and database: every success
or constraint failure of ADD COLUMN gives the database, or {name}`Database.extendColumn` of an added
cell ({name}`AddedCell`) at a target that holds a table, and a table with rows is not the table of
a refusal. Proof sketch: {name}`step_addColumn_cases` gives the two shapes, and a refusing statement
on a table with rows keeps the database ({name}`step_addColumn_refused_populated`). -/
theorem runStatement_addColumn_cases (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (column : CatalogColumn) (refuses : Bool) (database : Database) :
    (runStatement clock counters parameters (.addColumn target column refuses) database).effect.Satisfies
      (fun after => after = database ∨ ∃ table value, database.table target = some table ∧
        AddedCell table column value ∧ (refuses = true → table.rows = []) ∧
        after = database.extendColumn target column value) := by
  simp only [runStatement]
  apply Effect.satisfies_of_effectDatabase
  rcases step_addColumn_cases clock counters parameters target column refuses database with
    kept | ⟨table, value, found, added, eq⟩
  · exact .inl kept
  · by_cases refused : refuses = true ∧ table.rows ≠ []
    · obtain ⟨rfl, populated⟩ := refused
      exact .inl (step_addColumn_refused_populated clock counters parameters target column database found populated)
    · refine .inr ⟨table, value, found, added, fun flagged => ?_, eq⟩
      exact Classical.byContradiction fun populated => refused ⟨flagged, populated⟩

/-- For any catalog-dependent mapping, an ADD COLUMN statement preserves parent-schema
compatibility if the input has it, the mapping of the catalog with the column agrees on every old
declaration, the catalog with the column selects the same parent link for every old declaration, and
every declaration of the new column has a located parent equal to the selection of the catalog with the
column. The last premise is empty for a column without {lit}`REFERENCES`. Stored rows are not read.
Other error carriers require nothing. Proof sketch: {name}`runStatement_addColumn_cases` and
{name}`Database.ParentSchemasCompatible.addColumn`. -/
theorem runStatement_addColumn_parentSchemasCompatible (mapping : Catalog → ForeignKeyMapping)
    (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat) (column : CatalogColumn)
    (refuses : Bool) {database : Database}
    (holds : database.ParentSchemasCompatible (mapping database.catalog))
    (same : ∀ position table, database.table position = some table → ∀ key ∈ table.shape.allForeignKeys,
      (mapping (database.catalog.addColumn target column)).parent position key =
        (mapping database.catalog).parent position key)
    (selection : ∀ position table, database.table position = some table → ∀ key ∈ table.shape.allForeignKeys,
      (database.catalog.addColumn target column).parentLink key = database.catalog.parentLink key)
    (newKeys : ∀ table, database.table target = some table → ∀ key ∈ column.foreignKeys,
      ((mapping (database.catalog.addColumn target column)).parent target key).isLocated = true ∧
        (mapping (database.catalog.addColumn target column)).parent target key =
          (database.catalog.addColumn target column).parentLink key) :
    (runStatement clock counters parameters (.addColumn target column refuses) database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible (mapping after.catalog)) := by
  intro after kept
  rcases runStatement_addColumn_cases clock counters parameters target column refuses database after kept with
    rfl | ⟨table, value, found, _, _, rfl⟩
  · exact holds
  · rw [Database.extendColumn_catalog]
    exact Database.ParentSchemasCompatible.addColumn holds found column value same selection (newKeys table found)

/-- For every ADD COLUMN statement and database with compatible parent schemas under the selected
mapping: if every old declaration keeps its selected parent ({name}`Catalog.AddColumnKeepsSelection`)
and every declaration of the column has a located parent ({name}`Catalog.AddColumnLocatesNewKeys`),
the database after the statement has compatible parent schemas under its selected mapping. Other
error carriers require nothing. Proof sketch: the law for an arbitrary mapping function, where the
new mapping is the new selection by definition. -/
theorem runStatement_addColumn_parentSchemasCompatibleSelected (clock : Int) (counters : Counters)
    (parameters : List Value) (target : Nat) (column : CatalogColumn) (refuses : Bool) {database : Database}
    (holds : database.ParentSchemasCompatible database.catalog.foreignKeyMapping)
    (kept : database.catalog.AddColumnKeepsSelection target column)
    (locates : database.catalog.AddColumnLocatesNewKeys target column) :
    (runStatement clock counters parameters (.addColumn target column refuses) database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible after.catalog.foreignKeyMapping) :=
  let selection := fun position table found key declared =>
    (Catalog.AddColumnKeepsSelection_iff _ _ _).mp kept position table.shape (Database.tableAt_of_table found) key declared
  runStatement_addColumn_parentSchemasCompatible Catalog.foreignKeyMapping clock counters parameters target column
    refuses holds (by simpa only [Catalog.foreignKeyMapping_parent] using selection) selection fun _ _ key declared => by
      simp only [Catalog.foreignKeyMapping_parent]
      exact ⟨(Catalog.AddColumnLocatesNewKeys_iff _ _ _).mp locates key declared, trivial⟩

end Belay.Sqlite.Model
