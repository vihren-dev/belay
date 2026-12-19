module

public import Belay.Sqlite.Model.Catalog.ValidDropLaws
public import Belay.Sqlite.Model.Resolution.Ddl.ResolveAddColumn
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropCatalog

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The facts about the input catalog for each resolved statement.
* CREATE TABLE, VIEW, TRIGGER and INDEX append at the end. An index also refers to a table.
* ADD COLUMN refers to a table and the default fits its strict type ({name}`strictDefaultFits`).
* DROP COLUMN removes a droppable column and stores the catalog with that column removed.
* A rewrite meets the supplied relation between the original and new catalogs.
* DROP removes positions closed under dependencies ({name}`Catalog.DropClosed`).
* Other statements require nothing.

For example, {lean}`(Resolved.Statement.begin).SchemaLinkFor (fun _ _ => True) []` holds. -/
def Resolved.Statement.SchemaLinkFor (rewriteOk : Catalog → Catalog → Prop) (catalog : Catalog) : Resolved.Statement → Prop
  | .createTable target .. | .createView target .. | .createTrigger target .. => target = catalog.length
  | .createIndex target _ index => target = catalog.length ∧ (catalog.tableAt index.table).isSome = true
  | .addColumn target column _ => (catalog.tableAt target).isSome = true ∧ strictDefaultFits column = true
  | .dropColumn target index stored => catalog.droppable target index = true ∧ stored = catalog.dropColumn target index
  | .drop positions _ => catalog.DropClosed positions
  | .rewrite renamed => rewriteOk catalog renamed
  | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- The selected statement constructor determines which catalog facts are required.
Proof sketch: reduce the predicate for each constructor. -/
theorem Resolved.Statement.schemaLinkFor_iff (rewriteOk : Catalog → Catalog → Prop)
    (catalog : Catalog) (statement : Resolved.Statement) :
    statement.SchemaLinkFor rewriteOk catalog ↔ match statement with
  | .createTable target .. | .createView target .. | .createTrigger target .. => target = catalog.length
  | .createIndex target _ index => target = catalog.length ∧ (catalog.tableAt index.table).isSome = true
  | .addColumn target column _ => (catalog.tableAt target).isSome = true ∧ strictDefaultFits column = true
  | .dropColumn target index stored => catalog.droppable target index = true ∧ stored = catalog.dropColumn target index
  | .drop positions _ => catalog.DropClosed positions
  | .rewrite renamed => rewriteOk catalog renamed
  | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True := by cases statement <;> rfl

end Belay.Sqlite.Model
