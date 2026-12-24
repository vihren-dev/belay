module

public import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
public import Belay.Sqlite.Model.Catalog.KeyReadLaws
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Catalog.ParentMapLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Ddl.ForeignKeyAddColumnLaws
import all Belay.Sqlite.Model.Execution.Claims.ForeignKeyDdlConditions
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyAddColumnLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Foreign-key atoms through the ADD COLUMN statement, with separate row-mapping and
parent-selection premises. A refused or failed addition keeps the database; a success appends one
cell to each row of the target table and the declarations of the column to the table. -/

namespace Belay.Sqlite.Model

/-- For any mapping selected as a function of the catalog, an ADD COLUMN statement preserves row
references if the input has them and:
* the rows of the target are wide and the mapping reads only columns of the table
  ({name}`Database.AddColumnReads`);
* the mapping of the catalog with the column agrees on every old declaration;
* for each added cell, a statement that refuses a populated table needs no further fact, and every
  declaration of the new column is satisfied by each old row with the cell appended.
A refused or failed addition keeps the database. Other error carriers require nothing. Proof
sketch: {name}`runStatement_addColumn_cases` and {name}`Database.RowReferencesHold.addColumn`. -/
theorem runStatement_addColumn_rowReferences (mapping : Catalog → ForeignKeyMapping)
    (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat) (column : CatalogColumn)
    (refuses : Bool) {database : Database}
    (holds : database.RowReferencesHold (mapping database.catalog))
    (reads : ∀ table, database.table target = some table → database.AddColumnReads (mapping database.catalog) target table)
    (same : ∀ position table, database.table position = some table → ∀ key ∈ table.shape.allForeignKeys,
      (mapping (database.catalog.addColumn target column)).parent position key =
        (mapping database.catalog).parent position key)
    (newKeys : ∀ table value, database.table target = some table → AddedCell table column value →
      (refuses = true → table.rows = []) → ∀ key ∈ column.foreignKeys, ∀ row ∈ table.rows,
        ((mapping (database.catalog.addColumn target column)).link target key).satisfied
          (database.extendColumn target column value) (row.appendValues [Value.store column.affinity (value row)]) = true) :
    (runStatement clock counters parameters (.addColumn target column refuses) database).effect.Satisfies
      (fun after => after.RowReferencesHold (mapping after.catalog)) := by
  intro after kept
  rcases runStatement_addColumn_cases clock counters parameters target column refuses database after kept with
    rfl | ⟨table, value, found, added, flagged, rfl⟩
  · exact holds
  · rw [Database.extendColumn_catalog]
    exact Database.RowReferencesHold.addColumn holds found (reads table found) column value same
      (newKeys table value found added flagged)

/-- For any ADD COLUMN statement, both FK atoms under the catalog-selected mapping survive when
both hold initially and:
* the rows of the target are wide ({name}`Database.RowsWideAt`) and the declarations of the target
  name only its columns ({name}`Database.DeclarationsBelowAt`);
* the target table selects its parents below its width ({name}`Database.SelectionBelowAt`), so
  the new column changes no old selection and no selected parent key reads it;
* every declaration of the new column has a located parent in the catalog with the column;
* for each added cell, a statement that refuses a populated table needs no further fact, and every
  declaration of the new column is satisfied by each old row with the cell appended.
A column without {lit}`REFERENCES` has no obligation in the last two items. Other error carriers
require nothing. Proof sketch: the selection of every old declaration is unchanged
({name}`Catalog.parentLink_addColumn`), so the mapping of the catalog with the column agrees with the
old one; then apply the separate row and schema ADD COLUMN laws. -/
theorem runStatement_addColumn_foreignKeyAtoms (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (column : CatalogColumn) (refuses : Bool) {database : Database}
    (holds : database.ParentSchemasCompatible database.catalog.foreignKeyMapping ∧
      database.RowReferencesHold database.catalog.foreignKeyMapping)
    (wide : database.RowsWideAt target) (declared : database.DeclarationsBelowAt target)
    (below : database.SelectionBelowAt target)
    (locatedKeys : ∀ key ∈ column.foreignKeys, ((database.catalog.addColumn target column).parentLink key).isLocated = true)
    (newKeys : ∀ table value, database.table target = some table → AddedCell table column value →
      (refuses = true → table.rows = []) → ∀ key ∈ column.foreignKeys, ∀ row ∈ table.rows,
        ((database.catalog.addColumn target column).foreignKeyMapping.link target key).satisfied
          (database.extendColumn target column value) (row.appendValues [Value.store column.affinity (value row)]) = true) :
    (runStatement clock counters parameters (.addColumn target column refuses) database).effect.Satisfies
      (fun after => after.ParentSchemasCompatible after.catalog.foreignKeyMapping ∧
        after.RowReferencesHold after.catalog.foreignKeyMapping) := by
  rw [Database.RowsWideAt_iff] at wide
  rw [Database.DeclarationsBelowAt_iff] at declared
  rw [Database.SelectionBelowAt_iff] at below
  have selection : ∀ position table, database.table position = some table →
      ∀ key ∈ table.shape.allForeignKeys,
        (database.catalog.addColumn target column).parentLink key = database.catalog.parentLink key :=
    fun _ _ _ key _ => Catalog.parentLink_addColumn database.catalog target column key below
  intro after kept
  exact ⟨runStatement_addColumn_parentSchemasCompatible Catalog.foreignKeyMapping clock counters parameters target
      column refuses holds.1 (fun position table found key declared => by
        simpa only [Catalog.foreignKeyMapping_parent] using selection position table found key declared)
      selection (fun _ _ key declared => by simp only [Catalog.foreignKeyMapping_parent, locatedKeys key declared, and_self]) after kept,
    runStatement_addColumn_rowReferences Catalog.foreignKeyMapping clock counters parameters target column refuses
      holds.2 (fun table found => Database.AddColumnReads.of_selected database found (wide table found)
        (declared table found) (below table.shape (Database.tableAt_of_table found)))
      (fun position table found key declared => by
        simpa only [Catalog.foreignKeyMapping_parent] using selection position table found key declared) newKeys after kept⟩

/-! The laws of the schema statements for the mapping that the catalog selects, with the
conditions of {lit}`ForeignKeyDdlConditions`. Each is the law for an arbitrary mapping function
with its premises read from those conditions. -/

/-- For every ADD COLUMN statement and database with row references under the selected mapping:
if the database meets {name}`Database.AddColumnRowsCondition`, the database after the statement
has row references under its selected mapping. Other error carriers require nothing. Proof sketch:
the old selection is unchanged ({name}`Catalog.parentLink_addColumn`), and the law for an arbitrary
mapping function applies with the reads of {name}`Database.AddColumnReads.of_selected`. -/
theorem runStatement_addColumn_rowReferencesSelected (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (column : CatalogColumn) (refuses : Bool) {database : Database}
    (holds : database.RowReferencesHold database.catalog.foreignKeyMapping)
    (condition : database.AddColumnRowsCondition target column refuses) :
    (runStatement clock counters parameters (.addColumn target column refuses) database).effect.Satisfies
      (fun after => after.RowReferencesHold after.catalog.foreignKeyMapping) :=
  runStatement_addColumn_rowReferences Catalog.foreignKeyMapping clock counters parameters target column refuses
    holds (fun table found => Database.AddColumnReads.of_selected database found (((Database.RowsWideAt_iff _ _).mp condition.wide) table found)
      (((Database.DeclarationsBelowAt_iff _ _).mp condition.declared) table found) (((Database.SelectionBelowAt_iff _ _).mp condition.below) table.shape (Database.tableAt_of_table found)))
    (fun _ _ _ key _ => by
      simp only [Catalog.foreignKeyMapping_parent]
      exact Catalog.parentLink_addColumn database.catalog target column key ((Database.SelectionBelowAt_iff _ _).mp condition.below))
    condition.newKeys

end Belay.Sqlite.Model
