module

public import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumn
public import Belay.Sqlite.Model.Query.Calm.RowReferenceLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.ForeignKeyColumnLaws
import Belay.Sqlite.Model.Catalog.ForeignKeyMappingLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Mutation.Ddl.ForeignKeyAddColumnLinkLaws
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumn

public section

set_option doc.verso true

/-! Foreign-key atoms through ADD COLUMN on a database, with separate row-mapping and
parent-selection premises. The new column adds declarations to its table and one cell to each
row of it. -/

namespace Belay.Sqlite.Model

/-- For every database, supplied mappings and an ADD COLUMN at a target that holds a table: if the
database has row references under the first mapping, the table meets {name}`Database.AddColumnReads`,
the second mapping agrees with the first on every old declaration, and each new declaration of
the column is satisfied by each old row with the new cell appended, the database after
{name}`Database.addColumn` has row references under the second mapping. Rows of other tables are
unchanged and the parent selection may change. Proof sketch: an old declaration keeps its
comparison for the old row ({name}`ForeignKeyLink.satisfied_addColumn`) and for the row with the cell
appended ({name}`ForeignKeyLink.satisfied_append`); the new declarations are the last premise. -/
theorem Database.RowReferencesHold.addColumn {database : Database} {mapping nextMapping : ForeignKeyMapping}
    (holds : database.RowReferencesHold mapping) {target : Nat} {table : Table}
    (found : database.table target = some table) (reads : database.AddColumnReads mapping target table)
    (column : CatalogColumn) (value : Value)
    (same : ∀ position oldTable, database.table position = some oldTable →
      ∀ key ∈ oldTable.shape.allForeignKeys, nextMapping.parent position key = mapping.parent position key)
    (newKeys : ∀ key ∈ column.foreignKeys, ∀ row ∈ table.rows,
      (nextMapping.link target key).satisfied (database.addColumn target column value)
        (row.appendValues [Value.store column.affinity value]) = true) :
    (database.addColumn target column value).RowReferencesHold nextMapping := by
  simp only [Database.RowReferencesHold_iff, Table.RowReferencesHold_iff] at holds ⊢
  intro position grown present key declared row member
  have unchanged : ∀ oldTable, database.table position = some oldTable → key ∈ oldTable.shape.allForeignKeys →
      ∀ old ∈ oldTable.rows, (nextMapping.link position key).satisfied (database.addColumn target column value) old =
        true := by
    intro oldTable oldFound oldDeclared old oldMember
    have link : nextMapping.link position key = mapping.link position key := by
      simp only [ForeignKeyMapping.link_eq, same position oldTable oldFound key oldDeclared]
    rw [link, ForeignKeyLink.satisfied_addColumn database target column value found reads.wide _ old
      fun comparison selected => reads.parents position oldTable oldFound key oldDeclared comparison (by simpa only [ForeignKeyMapping.link_eq] using selected)]
    exact holds position oldTable oldFound key oldDeclared old oldMember
  by_cases here : position = target
  · subst here
    rw [Database.table_addColumn column value found, Option.some.injEq] at present
    subst present
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    rcases (CatalogTable.mem_allForeignKeys_appendColumn table.shape column key).mp declared with oldDeclared | fresh
    · have link : nextMapping.link position key = mapping.link position key := by
        simp only [ForeignKeyMapping.link_eq, same position table found key oldDeclared]
      rw [ForeignKeyLink.satisfied_append _ _ _ _ (by
        rw [link]
        have width := reads.wide.length_eq oldMember
        intro place inside
        exact width ▸ reads.children key oldDeclared place inside)]
      exact unchanged table found oldDeclared old oldMember
    · exact newKeys key fresh old oldMember
  · rw [Database.table_addColumn_other database column value here] at present
    exact unchanged grown present declared row member

end Belay.Sqlite.Model
