module

public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyCreateLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyDropCatalogLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyWrites
import all Belay.Sqlite.Model.Execution.Dispatch.RowLocalAddColumnLaws
import all Belay.Sqlite.Model.Execution.State.KeyRun
import all Belay.Sqlite.Model.Execution.State.Outcome

public section

set_option doc.verso true

/-! Conditions on DROP statements for the row contract of foreign-key atoms. The remaining
condition states when the implicit DELETE before DROP and the catalog removal preserve the
foreign-key frame under the mapping selected by each catalog. -/

namespace Belay.Sqlite.Model

/-- The conditions for the row atom, under the selected mapping, through a DROP that deletes the
rows of the first table with the rules of the statement: after the implicit DELETE of the first table
the catalog removal meets {name}`Database.DropForeignKeyFrame` at every clock, and a first position
without a table meets it for the input. The frame accepts a kept child whose rows all have NULL,
which permits the removal of a referenced parent after the DELETE. -/
def Database.EnforcedDropFrames (database : Database) (rules : Resolved.WriteRules) (positions : List Nat) : Prop :=
  (∀ clock target table, positions.head? = some target → database.table target = some table → ∀ after,
    (rowsKeys rules clock target (.delete target (table.scanRows.map (·.rowid)) false true false)
      database true).effect = .ok after → after.DropForeignKeyFrame positions after.catalog.foreignKeyMapping
        (after.catalog.drop positions).foreignKeyMapping) ∧
  (positions.head?.bind database.table = none → database.DropForeignKeyFrame positions
    database.catalog.foreignKeyMapping (database.catalog.drop positions).foreignKeyMapping)

end Belay.Sqlite.Model
