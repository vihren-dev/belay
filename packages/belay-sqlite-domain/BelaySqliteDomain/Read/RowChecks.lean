module

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import BelaySqliteDomain.Resolution.Exec -- shake: keep
public import BelaySqliteDomain.Values.Exec -- shake: keep

@[expose] public section

set_option doc.verso true

/-! The checks shared by stored rows and read-only integrity pragmas. -/

namespace Belay.Sqlite.Model

namespace LiteralData

/-- Read the cell at a column position, or {name}`Option.none` for a missing cell,
so a malformed row cannot supply an invented value. -/
def read (row : Row) (position : Nat) : Option Value := row.values[position]?

/-- Whether two stored key cells conflict: neither is NULL, and they are equal under
SQLite's comparison with the collation ({name}`Collation.compare`, {lit}`BINARY` when none
is given), so numbers by value, TEXT by its collation, BLOB by bytes, and values of
different storage classes never. Two copies of the text {lit}`a` conflict,
and two NULL cells never conflict. -/
def keyCellsEqual (first second : Value) (collation : Collation := .binary) : Bool :=
  first != .null && second != .null && collation.compare first second == .eq

/-- The value of a key term in a row: the cell of a column, or the value of an expression
over the row. Key expressions read no clock, so they evaluate at clock 0. A missing cell
gives {name}`Option.none`. -/
def termValue (row : Row) : KeyTerm → Option Value
  | .column position => read row position
  | .expression value => some (value.eval (.plain 0) row.values)

/-- Whether a key constrains the row: always for a key without filter, and for a partial
unique index when its filter is true for the row ({name}`Resolved.truthy`; NULL is not
true). -/
def keyApplies (key : UniqueKey) (row : Row) : Bool :=
  match key.filter with
  | none => true
  | some filter => Resolved.truthy (filter.eval (.plain 0) row.values)

/-- Whether a row satisfies a CHECK constraint: its condition is not false on the row, so
NULL passes (R-34109-39108). The value counts as a number, as {lit}`CAST AS NUMERIC` reads it
({name}`Resolved.truthy`, R-55435-14303). The model admits only CHECK conditions that read no clock,
so they evaluate at clock 0. -/
def checkHolds (row : Row) (check : CheckConstraint) : Bool :=
  let value := check.condition.eval (.plain 0) row.values
  value.isNull || Resolved.truthy value

/-- Whether a row satisfies every CHECK constraint of the table
({name}`CatalogTable.allChecks`); a table without CHECK constraints accepts every row. -/
def checksHold (shape : CatalogTable) (row : Row) : Bool :=
  shape.allChecks.all (checkHolds row)

end LiteralData

/-! Foreign-key checks and writes look up a child's parent ({lit}`fkLookupParent`,
ADR 0018, D4). A rowid lookup requires an integer after NUMERIC affinity.
A column lookup uses the parent index's affinity and collation. For a new row
that references its own columns, SQLite also compares the child and parent
values of that row under BINARY without applying affinity. -/

/-- The values of the selected child columns of a row, in parent-key order. Missing cells
read NULL. {name}`childPositions` retains duplicate selections. -/
def childValues (link : ForeignKeyLink) (key : ParentKey) (values : List Value) : List Value :=
  (childPositions link key).map (values.getD · .null)

/-- Whether a selected child key value is NULL: use {name}`childValues` for a located parent,
including repeated child columns, and the declaration's columns when no comparison is selected.
A NULL in an unused declaration column does not exempt a located key. For example, a selected
projection {lit}`[x,x]` ignores NULL in {lit}`y`, as SQLite's {lit}`OP_IsNull` checks do. -/
def ForeignKeyLink.hasNull (link : ForeignKeyLink) (values : List Value) : Bool :=
  match link.parent with
  | .located _ key => (childValues link key values).any (· == .null)
  | .missing | .mismatch _ => link.key.columns.any fun position => values.getD position .null == .null

/-- The affinity of a parent index column, as {lit}`sqlite3IndexAffinityStr` gives it: NUMERIC
for INTEGER, REAL and NUMERIC columns, and the column's own affinity otherwise. -/
def indexAffinity (column : CatalogColumn) : Affinity :=
  if numericAffinity column.affinity then .numeric else column.affinity

/-- Whether a parent row has the key of the child values for a key of columns, as the index
lookup finds it: each child value with the {name}`indexAffinity` of its parent column equals
the parent cell under the parent column's collation ({name}`LiteralData.keyCellsEqual`). -/
def indexHolds (parent : CatalogTable) (pairs : List (Nat × Nat)) (values : List Value) (row : Row) : Bool :=
  (pairs.zip values).all fun ((_, position), value) => match parent.columns[position]? with
    | none => false
    | some column => LiteralData.keyCellsEqual (row.values.getD position .null) (Value.store (indexAffinity column) value)
        column.collation

/-- Whether the rows hold a parent row for the child row's values ({lit}`fkLookupParent`): for a
rowid key, a row whose rowid is the child value with NUMERIC affinity when that is an integer
({lit}`OP_MustBeInt`); for a key of columns, a row of {name}`indexHolds`. With a new row of a
table that references itself, the row is its own parent when each child value equals its own
parent value under {lit}`BINARY` without affinity. -/
def parentFound (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink) (values : List Value)
    (rows : List Row) (itself : Option Row) : Bool :=
  let keyed := childValues link key values
  match key with
  | .rowid => match keyed.map numericStore with
    | [.integer rowid] => itself.any (·.rowid == rowid) || rows.any (·.rowid == rowid)
    | [] | [.null] | [.real _] | [.text _] | [.blob _] | _ :: _ :: _ => false
  | .columns pairs =>
    itself.any (fun row => (pairs.zip keyed).all fun ((_, position), value) =>
      LiteralData.keyCellsEqual value (row.values.getD position .null)) ||
    rows.any (indexHolds parent pairs keyed)

/-! Whether a child row of a foreign key has its parent in a database (ADR 0018, D4; ADR 0022,
D1), as the writes check it: with a NULL in its key, or with a parent row that the key finds
({name}`Belay.Sqlite.Model.parentFound`). {lit}`PRAGMA foreign_key_check` and the fact
{lit}`Database.RowReferencesHold` both use it. -/

/-- The rows of the table at a position, none for a position without a table. -/
def Database.rowsAt (database : Database) (position : Nat) : List Row :=
  (database.table position).map (·.rows) |>.getD []

/-- Whether a child row of a foreign key has what the key requires in the database: a NULL in
its key ({name}`ForeignKeyLink.hasNull`), or a row of the parent table that the key finds
({name}`parentFound`). A key whose parent table does not exist, or has no parent key
({name}`ParentLink.missing`, {name}`ParentLink.mismatch`), finds no parent row. -/
def ForeignKeyLink.satisfied (database : Database) (link : ForeignKeyLink) (row : Row) : Bool :=
  link.hasNull row.values || match link.parent with
    | .located parent key => match database.catalog.tableAt parent with
      | some shape => parentFound shape key link row.values (database.rowsAt parent) none
      | none => false
    | .mismatch _ | .missing => false

/-! The failures that {lit}`PRAGMA integrity_check` and {lit}`PRAGMA quick_check` report (ADR
0019, D2), with SQLite's text of each ({lit}`pragma.c` of SQLite 3.51.0), and the unique
indexes of a table that {lit}`integrity_check` checks, in SQLite's order. The rows of the
pragmas are in {lit}`PragmaRun`. -/

/-- One failure that a check pragma reports, with the names as declared. For example, a NULL
in the NOT NULL column {lit}`a` of table {lit}`t` is
{lean}`CheckFailure.null (name! "t") (name! "a")`. -/
inductive CheckFailure where
  /-- A row of a {lit}`WITHOUT ROWID` table whose primary key equals that of an earlier row:
  {lit}`row not in PRIMARY KEY order for t`. -/
  | order (table : Identifier)
  /-- A NULL in a NOT NULL column: {lit}`NULL value in t.a`. -/
  | null (table column : Identifier)
  /-- A cell that does not fit the type of its {lit}`STRICT` column:
  {lit}`non-INTEGER value in t.a`. -/
  | type (table column : Identifier) (type : StrictType)
  /-- A row for which a CHECK constraint is false: {lit}`CHECK constraint failed in t`. -/
  | check (table : Identifier)
  /-- A row whose entry in a unique index has an equal key to the next entry of the index:
  {lit}`non-unique entry in index i`. -/
  | unique (index : Identifier)
  deriving Repr, DecidableEq

/-- SQLite's text of the failure, as the bytes of the row that the pragma gives. For example
the text of {lean}`CheckFailure.check (name! "t")` is {lit}`CHECK constraint failed in t`. -/
def CheckFailure.text : CheckFailure → List UInt8
  | .order table => bytes! "row not in PRIMARY KEY order for " ++ table.bytes
  | .null table column => bytes! "NULL value in " ++ table.bytes ++ [46] ++ column.bytes
  | .type table column strict =>
    bytes! "non-" ++ strict.name.toUTF8.toList ++ bytes! " value in " ++ table.bytes ++ [46] ++ column.bytes
  | .check table => bytes! "CHECK constraint failed in " ++ table.bytes
  | .unique index => bytes! "non-unique entry in index " ++ index.bytes

/-- The text of the row of a check pragma without failures. -/
def checkOk : List UInt8 := bytes! "ok"

/-- A unique index of a table as {lit}`integrity_check` checks it: its name as declared, its
key, whether it is a {lit}`REPLACE` index, which SQLite keeps at the end of its list, and the
order of its entries with equal keys. -/
structure CheckedIndex where
  /-- The name of the index; {lit}`sqlite_autoindex_t_N` for the index of a constraint. -/
  name : Identifier
  /-- The key of the index. -/
  key : UniqueKey
  /-- Whether the index is the index of a constraint with {lit}`ON CONFLICT REPLACE`. -/
  replace : Bool
  /-- Whether SQLite orders the entries with equal keys by the primary key in ascending order,
  against the scan order of the table: the index of a constraint of a {lit}`WITHOUT ROWID`
  table with {lit}`PRIMARY KEY DESC` ({lit}`bAscKeyBug` in {lit}`build.c`). When it is false,
  the entries with equal keys are in scan order. -/
  ascendingTies : Bool
  deriving Repr, DecidableEq

/-- The indexes of the constraints of the table with the name, in the order of
{name}`CatalogTable.constraintKeys`, numbered from 1 ({name}`autoindexName`). The primary key of a
{lit}`WITHOUT ROWID` table is not among them: {lit}`integrity_check` checks the order of its rows
instead. In a {lit}`WITHOUT ROWID` table with {lit}`PRIMARY KEY DESC`, SQLite appends the primary
key to these indexes in ascending order ({name}`CheckedIndex.ascendingTies`). -/
def CatalogTable.constraintIndexes (name : Identifier) (table : CatalogTable) : List CheckedIndex :=
  table.constraintKeys.zipIdx.filterMap fun ((positions, replace, primary), number) =>
    if primary && table.withoutRowid then none
    else some { name := autoindexName name (number + 1), key := UniqueKey.ofColumns table.columns positions,
                replace := replace, ascendingTies := table.withoutRowid && table.primaryKeyDescending }

/-- The unique indexes of {lit}`CREATE UNIQUE INDEX` on the table at the catalog position, in
catalog order, with their names. SQLite appends the primary key of a {lit}`WITHOUT ROWID` table
to them in the order of the table, so their entries with equal keys are in scan order. -/
def Catalog.declaredIndexes (catalog : Catalog) (position : Nat) : List CheckedIndex :=
  catalog.filterMap fun object => match object.entry with
    | .index index =>
      if index.table == position && index.unique then
        some { name := object.name, key := index.uniqueKey, replace := false, ascendingTies := false }
      else none
    | .table _ | .view _ | .trigger _ => none

/-- The unique indexes that {lit}`integrity_check` checks for the table at the catalog position
with the name, in SQLite's order ({lit}`pTab->pIndex`): newest first, so the indexes of
{lit}`CREATE UNIQUE INDEX` ({name}`Catalog.declaredIndexes`) in reverse catalog order before the
indexes of the constraints ({name}`CatalogTable.constraintIndexes`) in reverse order, and then
the {lit}`REPLACE` indexes moved to the end. -/
def Catalog.checkedIndexes (catalog : Catalog) (position : Nat) (name : Identifier) (table : CatalogTable) :
    List CheckedIndex :=
  let newest := (table.constraintIndexes name ++ catalog.declaredIndexes position).reverse
  newest.filter (!·.replace) ++ newest.filter (·.replace)

/-! The tables that a check pragma walks (ADR 0019, D2): the catalog positions that it checks,
and the items, such as rows or failures, of each table that gives items. Without a table name,
SQLite walks the tables in the order of its schema hash table, which the model does not
describe, so a pragma gives an exact output only when at most one table gives items. -/

/-- The catalog positions that a check pragma checks: the position {lit}`table`, or every
position with {lean}`(none : Option Nat)`. -/
def Database.checkPositions (database : Database) : Option Nat → List Nat
  | some position => [position]
  | none => List.range database.catalog.length

/-- The items of each table at the positions that gives items ({lit}`items`), in the order of
the positions. A position without a table gives none. -/
def Database.blocks {α : Type} (database : Database) (positions : List Nat) (items : Nat → Table → List α) :
    List (List α) :=
  positions.filterMap fun position => (database.table position).bind fun table =>
    match items position table with
    | [] => none
    | found => some found

end Belay.Sqlite.Model
