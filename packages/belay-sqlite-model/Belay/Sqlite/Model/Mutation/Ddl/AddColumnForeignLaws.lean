module

public import Belay.Sqlite.Model.Mutation.Ddl.AddColumn
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumn
import Belay.Sqlite.Model.Catalog.ForeignKeyColumnLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every database, supplied mappings and an ADD COLUMN at a target that holds a table: if the
database has compatible parent schemas under the first mapping, the second mapping agrees with it
on every old declaration, the catalog with the column selects the same parent link for every old
declaration, and every declaration of the column has a located parent in the second mapping equal to
the selection of the catalog with the column, the database after {name}`Database.addColumn` has
compatible parent schemas under the second mapping. Stored rows are not read. The last premise
is empty for a column without {lit}`REFERENCES`. Proof sketch: an old declaration keeps its
located mapping and its selection; a new declaration is the last premise. -/
theorem Database.ParentSchemasCompatible.addColumn {database : Database} {mapping nextMapping : ForeignKeyMapping}
    (holds : database.ParentSchemasCompatible mapping) {target : Nat} {table : Table}
    (found : database.table target = some table) (column : CatalogColumn) (value : Value)
    (same : ∀ position oldTable, database.table position = some oldTable →
      ∀ key ∈ oldTable.shape.allForeignKeys, nextMapping.parent position key = mapping.parent position key)
    (selection : ∀ position oldTable, database.table position = some oldTable →
      ∀ key ∈ oldTable.shape.allForeignKeys,
        (database.catalog.addColumn target column).parentLink key = database.catalog.parentLink key)
    (newKeys : ∀ key ∈ column.foreignKeys,
      (nextMapping.parent target key).isLocated = true ∧
        nextMapping.parent target key = (database.catalog.addColumn target column).parentLink key) :
    (database.addColumn target column value).ParentSchemasCompatible nextMapping := by
  simp only [Database.ParentSchemasCompatible_iff, Table.ParentSchemasCompatible_iff] at holds ⊢
  intro position grown present key declared
  have unchanged : ∀ oldTable, database.table position = some oldTable → key ∈ oldTable.shape.allForeignKeys →
      (nextMapping.parent position key).isLocated = true ∧
        nextMapping.parent position key = (database.catalog.addColumn target column).parentLink key := by
    intro oldTable oldFound oldDeclared
    rw [same position oldTable oldFound key oldDeclared, selection position oldTable oldFound key oldDeclared]
    exact holds position oldTable oldFound key oldDeclared
  by_cases here : position = target
  · subst here
    rw [Database.table_addColumn column value found, Option.some.injEq] at present
    subst present
    rcases (CatalogTable.mem_allForeignKeys_appendColumn table.shape column key).mp declared with oldDeclared | fresh
    · exact unchanged table found oldDeclared
    · exact newKeys key fresh
  · rw [Database.table_addColumn_other database column value here] at present
    exact unchanged grown present declared

end Belay.Sqlite.Model
