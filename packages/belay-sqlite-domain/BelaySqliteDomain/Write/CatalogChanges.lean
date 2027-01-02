module

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Resolution.Exec -- shake: keep
public import BelaySqliteDomain.Values.Exec -- shake: keep
public import BelaySqliteDomain.Write.LiteralDomain

@[expose] public section

set_option doc.verso true

/-! What a rename leaves in a catalog. A rename of a table or a column changes names: of the
object, of columns, in the labels of CHECK constraints and in the foreign keys that name a parent.
It changes no position, no kind of object, no type, no key and no resolved expression. The
{lit}`outline` of a catalog is the catalog with these names taken out. Two catalogs with one outline
give the same facts about the rows of every table, and the run of a rename checks the outline
({lit}`step`), so a law about rows needs no fact about the resolver. -/

namespace Belay.Sqlite.Model

/-- The CHECK constraint without its label and its source text, the two places where a rename
writes a new name. -/
def CheckConstraint.blankNames (check : CheckConstraint) : CheckConstraint :=
  { check with label := "", source := none }

/-- The foreign key without the names of its parent table and parent columns, the places where a
rename writes a new name. The positions of its child columns stay. -/
def ForeignKey.blankNames (key : ForeignKey) : ForeignKey :=
  { key with table := Identifier.ofString "", referenced := [] }

/-- The column without its name and without the names in its CHECK constraints and foreign keys. -/
def CatalogColumn.blankNames (column : CatalogColumn) : CatalogColumn :=
  { column with
    name := Identifier.ofString ""
    checks := column.checks.map CheckConstraint.blankNames
    foreignKeys := column.foreignKeys.map ForeignKey.blankNames }

/-- The table without the names of its columns and without the names in its CHECK constraints and
foreign keys, and without the note that a column rename quoted a name ({name}`CatalogTable.quotedRename`). -/
def CatalogTable.blankNames (table : CatalogTable) : CatalogTable :=
  { table with
    columns := table.columns.map CatalogColumn.blankNames
    checks := table.checks.map CheckConstraint.blankNames
    foreignKeys := table.foreignKeys.map ForeignKey.blankNames
    quotedRename := false }

/-- The part of a catalog object that a rename keeps: a table without names, an index as it is,
and only the kind of a view or a trigger, whose definitions are syntax that a rename rewrites. -/
inductive CatalogOutline where
  /-- A table without names ({name}`CatalogTable.blankNames`). -/
  | table (shape : CatalogTable)
  /-- A view. -/
  | view
  /-- An index, which names its table by position. -/
  | index (index : CatalogIndex)
  /-- A trigger. -/
  | trigger
  deriving DecidableEq

/-- The outline of the content of a catalog object ({name}`CatalogOutline`). -/
def CatalogEntry.outline : CatalogEntry → CatalogOutline
  | .table shape => .table shape.blankNames
  | .view _ => .view
  | .index definition => .index definition
  | .trigger _ => .trigger

/-- The outlines of the objects of a catalog, in order. The rename check compares these
outlines before storing the new catalog. -/
def Catalog.outline (catalog : Catalog) : List CatalogOutline := catalog.map (·.entry.outline)

/-- The parent that the foreign keys of each table select, in the order of the objects of the
catalog and of {name}`CatalogTable.allForeignKeys`: the parent table and parent key that
{name}`Catalog.parentLink` finds by name. An object that is not a table has none. A rename writes the
new name of a parent in the foreign keys that name it, so it leaves these links as they are. -/
def Catalog.selectedParents (catalog : Catalog) : List (List ParentLink) :=
  catalog.map fun object => match object.entry with
    | .table table => table.allForeignKeys.map catalog.parentLink
    | .index _ | .view _ | .trigger _ => []

/-- Whether the new catalog is the old catalog after a change of names: it has the same outline
({name}`Catalog.outline`). The run of a rename stores the new catalog only then. A rename can make a foreign
key find a parent that it did not find before (the key named the new name of the table, and no table had it),
so the foreign keys of the new catalog need not select the same parents; the statement theorems about foreign keys
name that as a condition of the rename ({lit}`Resolved.Statement.ForeignKeyRowsCondition`). -/
def Catalog.sameOutline (old new : Catalog) : Bool := new.outline == old.outline

/-- Whether the new catalog is the old catalog after a change that keeps the outline and the parent
that each foreign key selects ({name}`Catalog.outline`, {name}`Catalog.selectedParents`). The run of DROP COLUMN
stores the catalog of its statement only then. -/
def Catalog.keepsOutline (old new : Catalog) : Bool :=
  new.outline == old.outline && new.selectedParents == old.selectedParents

/-! The rows and the database after ALTER TABLE DROP COLUMN (ADR 0019, D4): the cell of the dropped column
leaves every row of its table. Rowids, row order, the other cells in their order and every other table stay.
{lit}`Database.dropColumn` is what {lit}`step` stores for a dropped column. -/

/-- The row without the cell at the index. The rowid stays. A row that has no cell at the index stays
as it is. -/
def Row.dropValue (index : Nat) (row : Row) : Row :=
  { row with values := row.values.eraseIdx index }

/-- DROP COLUMN in the database: store the catalog of the statement, and remove the cell at the index
from each row of the table at the position ({name}`Row.dropValue`). Rowids, row order, the other cells and every
other position are unchanged. -/
def Database.dropColumn (database : Database) (position index : Nat) (stored : Catalog) : Database :=
  { catalog := stored, rows := database.rows.modify position (·.map (Row.dropValue index)) }

/-- Whether the model runs a DROP COLUMN statement on the database: the column can leave the table
({name}`Catalog.droppable`), and the catalog of the statement has the outline of the catalog without the column
and the selected parents of it ({name}`Catalog.keepsOutline`), so that a view or a trigger may change its
definition and nothing else may differ. When it does not, {lit}`step` fails as {lit}`ExecutionError.unmodeled`
and keeps the database. -/
def Database.runsDropColumn (database : Database) (position index : Nat) (stored : Catalog) : Bool :=
  database.catalog.droppable position index && (database.catalog.dropColumn position index).keepsOutline stored

/-- Compute trailing cells from the original row, with each new column's affinity applied.
All old cells, rowids and the order of the rows stay unchanged. -/
def Table.extendColumns (table : Table) (columns : List (CatalogColumn × (Row → Value))) : Table :=
  { table with
    shape.columns := table.shape.columns ++ columns.map Prod.fst
    rows := table.rows.map fun row =>
      row.appendValues (columns.map fun (column, value) => Value.store column.affinity (value row)) }

/-- Extend every row by the same list of defaults. Use NULL for an absent default. -/
def Table.appendColumns (table : Table) (columns : List (CatalogColumn × Value)) : Table :=
  table.extendColumns (columns.map fun (column, value) => (column, fun _ => value))

/-- Install one column and compute its cell from each existing row. The schema operation
and the row operation leave other tables unchanged. -/
def Database.extendColumn (database : Database) (position : Nat) (column : CatalogColumn)
    (value : Row → Value) : Database :=
  { catalog := database.catalog.addColumn position column,
    rows := database.rows.modify position fun rows =>
      rows.map fun row => row.appendValues [Value.store column.affinity (value row)] }

/-- Extend the table at the position with a single ordinary default, using NULL if absent. -/
def Database.addColumn (database : Database) (position : Nat) (column : CatalogColumn) (value : Value) :
    Database :=
  database.extendColumn position column fun _ => value

/-- The conditions for CREATE INDEX on this database:

* the catalog finds the named table at some position with some shape;
* neither the table name nor the index name is reserved, and no table or index uses the
  index name ({name}`Catalog.find` ignores triggers);
* the terms and optional filter resolve over that table under the context's DQS setting;
* if the new index is unique, its resolved key has no conflicting pair among that table's
  rows ({name}`LiteralData.uniqueRows`). A nonunique index imposes no row condition.

Use these conditions for a success claim when SQL cannot inspect the index name. -/
def CreateIndexConditions (context : ResolveContext) (database : Database)
    (name : Identifier) (unique : Bool) (tableName : Identifier)
    (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr) : Prop :=
  ∃ position table keys resolvedFilter,
    database.catalog.findTable tableName = some (position, table) ∧
    reservedName tableName = false ∧ reservedName name = false ∧ database.catalog.find name = none ∧
    indexKeys context.profile.dqsDdl (Scope.single tableName table.columns !table.withoutRowid) table.columns terms = .ok keys ∧
    indexFilter context.profile.dqsDdl (Scope.single tableName table.columns !table.withoutRowid) filter = .ok resolvedFilter ∧
    (unique = true → LiteralData.uniqueRows
      ({ table := position, keys, unique, filter := resolvedFilter } : CatalogIndex).uniqueKey
      (database.rows.getD position []) = true)

end Belay.Sqlite.Model
