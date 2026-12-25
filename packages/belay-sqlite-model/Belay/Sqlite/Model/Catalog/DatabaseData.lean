module

import Belay.Sqlite.Model.Bags.Exec
public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The parent key of a foreign key (ADR 0018, D4), as SQLite's {lit}`sqlite3FkLocateIndex`
finds it: the parent's rowid, or the columns of a unique index of the parent whose columns are
the referenced columns. A foreign key without such a key is SQLite's
{lit}`foreign key mismatch` when a write needs it. -/

namespace Belay.Sqlite.Model

/-- Set whether the last foreign key of a table so far is deferred, as
{lit}`sqlite3DeferForeignKey` does: the last key of the table constraints, else the last key of
the last column that has one; a table without a foreign key stays. -/
def CatalogTable.deferLast (table : CatalogTable) (deferred : Bool) : CatalogTable :=
  let setLast (keys : List ForeignKey) := keys.modify (keys.length - 1) fun key => { key with deferred }
  if !table.foreignKeys.isEmpty then { table with foreignKeys := setLast table.foreignKeys }
  else match table.columns.reverse.findIdx? (!·.foreignKeys.isEmpty) with
    | none => table
    | some back =>
      let position := table.columns.length - 1 - back
      { table with columns := table.columns.modify position fun column =>
          { column with foreignKeys := setLast column.foreignKeys } }

/-- How the rows of a foreign key find their parent row. For example, a {lit}`REFERENCES p` of
a parent {lit}`p(id INTEGER PRIMARY KEY)` is {lean}`ParentKey.rowid`. -/
inductive ParentKey where
  /-- The parent's rowid: a key of one column that names the parent's {lit}`INTEGER PRIMARY KEY`,
  or names no column of a parent that has one. -/
  | rowid
  /-- The columns of a unique index of the parent: each pair is a column position of the child
  and the parent column position that it references. -/
  | columns (pairs : List (Nat × Nat))
  deriving Repr, DecidableEq

/-- The column positions and collations of each unique index of a table that a parent key can
use, with whether it is the index of the primary key: the primary key unless it is the rowid
alias, the {lit}`UNIQUE` constraints, and each unique index on the table without a filter whose
terms are all columns. SQLite keeps no index for an {lit}`INTEGER PRIMARY KEY`. -/
def Catalog.parentIndexes (catalog : Catalog) (position : Nat) (table : CatalogTable) :
    List (Bool × List (Nat × Collation)) :=
  let ofColumns (positions : List Nat) :=
    positions.map fun column => (column, (table.columns[column]?.map (·.collation)).getD .binary)
  let primary := if table.primaryKey.isEmpty || (table.rowidAlias.isSome && table.primaryKey == table.rowidAlias.toList)
    then [] else [(true, ofColumns table.primaryKey)]
  primary ++ table.uniqueKeys.map (fun key => (false, ofColumns key)) ++
    catalog.filterMap fun object => match object.entry with
      | .index index =>
        if index.table != position || !index.unique || index.filter.isSome then none
        else (index.keys.mapM fun (key : IndexKey) => match key.term with
          | .column column => some (column, key.collation)
          | .expression _ => none).map (false, ·)
      | .table _ | .view _ | .trigger _ => none

/-- The pairs of an index that the foreign key's referenced columns name, as
{lit}`sqlite3FkLocateIndex` matches them: the index has one column for each column of the key,
each index column has its column's own collation, and each one is named by a referenced column
(compared by folded name), which gives the child column at the same place. None when an index
column fails. -/
def matchIndex (parent : CatalogTable) (key : ForeignKey) (index : List (Nat × Collation)) :
    Option (List (Nat × Nat)) :=
  if index.length != key.columns.length then none
  else index.mapM fun (column, collation) => do
    let definition ← parent.columns[column]?
    if collation != definition.collation then none
    let place ← key.referenced.findIdx? (·.sameName definition.name)
    let child ← key.columns[place]?
    return (child, column)

/-- The parent key of a foreign key in the parent table at the position
({lit}`sqlite3FkLocateIndex`), or none, which is SQLite's {lit}`foreign key mismatch`:
* a key of one column whose parent has an {lit}`INTEGER PRIMARY KEY` is the rowid when it names
  no column or names that column;
* a key that names no column uses the index of the primary key, with the child columns in key
  order, when the primary key has as many columns as the key;
* a key that names columns uses the first unique index whose columns they name
  ({name}`matchIndex`). -/
def Catalog.parentKey (catalog : Catalog) (position : Nat) (parent : CatalogTable) (key : ForeignKey) :
    Option ParentKey :=
  let aliasNamed := match parent.rowidAlias, key.referenced with
    | some _, [] => true
    | some alias, [name] => (parent.columns[alias]?).any (·.name.sameName name)
    | some _, _ :: _ :: _ | none, _ => false
  if key.columns.length == 1 && aliasNamed then some .rowid
  else
    let indexes := catalog.parentIndexes position parent
    if key.referenced.isEmpty then
      (indexes.find? (·.1)).bind fun (_, index) =>
        if index.length == key.columns.length then some (.columns (key.columns.zip (index.map (·.1)))) else none
    else (indexes.findSome? fun (_, index) => matchIndex parent key index).map .columns

/-- What a foreign key refers to: a table with its parent key, an incompatible table
or view, or no table or view with the referenced name. -/
inductive ParentLink where
  /-- The parent table and its parent key. -/
  | located (position : Nat) (key : ParentKey)
  /-- A table without a suitable parent key, or a view, occupies the position
  ({lit}`foreign key mismatch`). A view cannot supply an FK parent key. -/
  | mismatch (position : Nat)
  /-- No table or view has the referenced name. -/
  | missing
  deriving Repr, DecidableEq

/-- One foreign key of the catalog: the position of its child table, the key, and what it
refers to. -/
structure ForeignKeyLink where
  /-- The catalog position of the table that has the foreign key. -/
  child : Nat
  /-- The foreign key. -/
  key : ForeignKey
  /-- The parent table and key that it refers to. -/
  parent : ParentLink
  deriving Repr, DecidableEq

/-- The child columns selected by the parent comparison, in parent-key order, including
repeated columns. A rowid comparison selects the first declared child column. For example,
a parent mapping that selects {lit}`x` twice has projection {lit}`[x,x]`, not {lit}`[x,y]`.
Lookups, scans and action targets share this projection. -/
def childPositions (link : ForeignKeyLink) (key : ParentKey) : List Nat :=
  match key with
  | .rowid => link.key.columns.take 1
  | .columns pairs => pairs.map (·.1)

/-- The parent link of a foreign key. A view gives a mismatch without expanding its
body, including when its SELECT refers to a missing table. -/
def Catalog.parentLink (catalog : Catalog) (key : ForeignKey) : ParentLink :=
  match catalog.findTable key.table with
  | none => match catalog.findView key.table with
    | some (position, _) => .mismatch position
    | none => .missing
  | some (position, parent) => match catalog.parentKey position parent key with
    | some found => .located position found
    | none => .mismatch position

/-- Every foreign key of the catalog in the order in which SQLite creates them: the tables in
catalog order and the keys of each in {name}`CatalogTable.allForeignKeys` order. -/
def Catalog.foreignKeyLinks (catalog : Catalog) : List ForeignKeyLink :=
  catalog.zipIdx.flatMap fun (object, position) => match object.entry with
    | .table table => table.allForeignKeys.map fun key => { child := position, key, parent := catalog.parentLink key }
    | .index _ | .view _ | .trigger _ => []

/-- The foreign keys of the table at the position, newest first, as SQLite keeps them in the
table's list. -/
def childLinks (links : List ForeignKeyLink) (position : Nat) : List ForeignKeyLink :=
  (links.filter (·.child == position)).reverse

/-- The foreign keys that reference the table at the position, newest first, as SQLite keeps
them in the schema's list of references: those with a parent key, and those without one
({name}`ParentLink.mismatch`). -/
def parentLinks (links : List ForeignKeyLink) (position : Nat) : List ForeignKeyLink :=
  (links.filter fun link => match link.parent with
    | .located parent _ | .mismatch parent => parent == position
    | .missing => false).reverse

/-! Read a table at a catalog position without resolving a foreign key.
ParentKeyLookup.lean uses the catalog to find parent keys. -/


/-- The table at a catalog position, or {lean}`(none : Option CatalogTable)` for a
non-table object or a position past the end. -/
def Catalog.tableAt (catalog : Catalog) (position : Nat) : Option CatalogTable :=
  match catalog[position]? with
  | some { entry := .table table, .. } => some table
  | some { entry := .index _, .. } | some { entry := .view _, .. } | some { entry := .trigger _, .. } => none
  | none => none

/-! A database pairs the catalog with stored rows so the model can check shapes and read tables by position. -/


/-- A table as a database shows it: its catalog entry and its stored rows. The database
does not store this structure; {lit}`Database.table` builds it from the catalog. Use an
empty row list for an empty table. -/
structure Table where
  /-- Columns and keys: the catalog entry of the table. -/
  shape : CatalogTable
  /-- Stored rows in observation order, including physical rowids. -/
  rows : List Row
  deriving Repr, DecidableEq

/-- Keep the stored rows that satisfy the predicate, in their original order and with the
same table shape. For example, {lean}`table.filterRows (fun _ => false)` empties the table. -/
def Table.filterRows (table : Table) (keep : Row → Bool) : Table :=
  { table with rows := table.rows.filter keep }

/-- The schema and the stored rows. {lit}`rows` has one entry for each catalog object,
at the object's position; indexes, views and triggers have no rows. {lean}`({} : Database)` is the
empty database. -/
structure Database where
  /-- The schema: every catalog object, in creation order. -/
  catalog : Catalog := []
  /-- The stored rows of the object at each catalog position, in observation order,
  including physical rowids. -/
  rows : List (List Row) := []
  deriving Repr, DecidableEq

/-- The table at a catalog position: its catalog entry with its stored rows, or
{lean}`(none : Option Table)` for a non-table or past-end position. -/
def Database.table (database : Database) (position : Nat) : Option Table :=
  (database.catalog.tableAt position).map fun shape => { shape, rows := database.rows.getD position [] }

/-- The database after CREATE TABLE: the table with the name at the end of the catalog
({name}`Catalog.createTable`) and an empty row store at the end of the rows. For example, on the empty
database the new table is at position 0 with no rows. -/
def Database.createTable (database : Database) (name : Identifier) (table : CatalogTable) : Database :=
  { catalog := database.catalog.createTable name table, rows := database.rows ++ [[]] }

/-- Run CREATE TABLE. Add a second empty row store when SQLite creates its sequence table. -/
def Database.createTableWithSequence (database : Database) (name : Identifier) (table : CatalogTable) : Database :=
  let created := database.createTable name table
  if created.catalog.needsSequence table then created.createTable Catalog.sequenceName Catalog.sequenceTable else created

/-- A database with the named tables at positions 0, 1, … in order, each with its
entry and rows: {lean}`Database.ofTables [(name! "t", { shape := { columns := [] }, rows := [] })]`
has one empty table without columns. Use {lit}`Catalog.emptyDatabase` for a catalog with
indexes. -/
def Database.ofTables (tables : List (Identifier × Table)) : Database :=
  { catalog := tables.map fun (name, table) => { name, entry := .table table.shape },
    rows := tables.map (·.2.rows) }

/-- DROP INDEX or DROP TABLE in the database: the catalog without the objects at the
positions ({name}`Catalog.drop`), and the stored rows without the rows at those positions,
so each kept object keeps its rows at its new position. -/
def Database.drop (database : Database) (positions : List Nat) : Database :=
  { catalog := database.catalog.drop positions,
    rows := (database.rows.zipIdx.filter fun (_, position) => !positions.contains position).map Prod.fst }

/-- Store the rows at the position and keep the catalog and every other position. A
position past the end of {lit}`rows` is unchanged. -/
def Database.setRows (database : Database) (position : Nat) (rows : List Row) : Database :=
  { database with rows := database.rows.set position rows }

/-- Whether a key is nonempty and names only positions below the width. A key may name a
column twice, as SQLite accepts {lit}`PRIMARY KEY(a, a)`:
{assert}`supportedKey 2 [1, 0] = true`, {assert}`supportedKey 2 [1, 1] = true`. -/
def supportedKey (width : Nat) (key : List Nat) : Bool :=
  !key.isEmpty && key.all (· < width)

/-- Whether the rowid alias of a table is as the resolver makes it: a table without an alias
requires nothing. An alias is a position below the number of columns, whose column is not
generated and has INTEGER affinity, and it is the whole primary key, in a table that is not
{lit}`WITHOUT ROWID`. This is a rule of the model's catalog, not of SQLite: SQLite makes such an
alias only from an INTEGER PRIMARY KEY, and the resolver does too, but a table that a Lean user
builds can break the rule, and then the model does not describe the table. -/
def CatalogTable.aliasSupported (table : CatalogTable) : Bool :=
  match table.rowidAlias with
  | none => true
  | some position => table.primaryKey == [position] && !table.withoutRowid &&
      (table.columns[position]?.any fun column => column.generated.isNone && column.affinity == .integer)

/-- Whether every CHECK constraint of the table, of a column or of the table, reads only
columns below the number of columns of the table ({name}`Resolved.Expr.readsBelow`). This is a
rule of the model's catalog, not of SQLite: the resolver resolves each CHECK over the columns of
its table, but a table that a Lean user builds can have a CHECK that reads a missing column, which
reads NULL, and then the model does not describe the table. -/
def CatalogTable.checksReadBelow (table : CatalogTable) : Bool :=
  table.allChecks.all fun check => check.condition.readsBelow table.columns.length

/-- Admit a table entry under the limits: at least one column and at most the
column limit, no two columns with one folded name, no rowid column name, keys that
satisfy {name}`supportedKey`, a rowid alias as {name}`CatalogTable.aliasSupported` says, and
CHECK constraints that read only columns of the table ({name}`CatalogTable.checksReadBelow`). -/
def CatalogTable.supported (limits : Limits) (table : CatalogTable) : Bool :=
  !table.columns.isEmpty && table.columns.length ≤ limits.columns &&
    (table.columns.map (·.name.folded)).eraseDups.length == table.columns.length &&
    !table.columns.any (rowidName ·.name) &&
    (table.primaryKey.isEmpty || supportedKey table.columns.length table.primaryKey) &&
    table.uniqueKeys.all (supportedKey table.columns.length) &&
    table.aliasSupported && table.checksReadBelow

/-- Whether a declared type makes a single-column primary key an alias for the
rowid: the text equals {lit}`INTEGER` with ASCII case ignored ({lit}`lang_createtable.html`,
R-56094-57830). {lit}`INT` and {lit}`BIGINT` do not. -/
def aliasesRowid (declaredType : Option String) : Bool :=
  declaredType.map String.toUpper == some "INTEGER"

/-- SQLite allows AUTOINCREMENT only on an INTEGER PRIMARY KEY rowid alias. The ordinary
{name}`CatalogTable.aliasSupported` test also checks the key and rowid kind. -/
def CatalogTable.autoKeySupported (table : CatalogTable) : Bool :=
  !table.autoIncrement || table.rowidAlias.any fun index =>
    table.columns[index]?.any fun column => aliasesRowid column.declaredType

/-- Admit one catalog object. A table satisfies {lit}`CatalogTable.supported` and
{lit}`CatalogTable.autoKeySupported`. A reserved name requires the canonical shape
of the sequence table or a statistics table. An index names a table position of the catalog, a supported
key of that table and a name that is not reserved. A trigger has a name that is not reserved
and names a table of the catalog unless temporary. SQLite resolves a TEMP trigger's target
on the connection, so the table can belong to another schema.
A view has a name that is not reserved. Its body
may refer to missing objects or other views; validity imposes no resolved-body condition. -/
def CatalogObject.supported (limits : Limits) (catalog : Catalog) (object : CatalogObject) : Bool :=
  match object.entry with
  | .table table => table.supported limits && (table.autoKeySupported &&
      (!reservedName object.name || (object.name == Catalog.sequenceName && table == Catalog.sequenceTable) ||
      (statisticsColumns object.name.folded).any fun names =>
        table == { columns := names.map fun name => { name, declaredType := none } }))
  | .index index => !reservedName object.name &&
      (catalog.tableAt index.table).any fun table => index.supported table.columns.length
  | .trigger trigger => !reservedName object.name && (trigger.temporary || (catalog.findTable trigger.table).isSome)
  | .view _ => !reservedName object.name

/-- Admit a catalog: unique folded names of its tables, views and indexes, and every object
supported. -/
def Catalog.supported (limits : Limits) (catalog : Catalog) : Bool :=
  catalog.foldedNames.eraseDups.length == (catalog.filter (!·.isTrigger)).length &&
    catalog.all (·.supported limits catalog)

/-- For the given limits, the catalog satisfies {name}`Catalog.supported`. The
empty catalog is valid under every limit. -/
def Catalog.Valid (limits : Limits) (catalog : Catalog) : Prop := catalog.supported limits = true

/-- Decide {name}`Catalog.Valid` by computing {name}`Catalog.supported`, so a literal
catalog's validity can be proved with {lit}`decide`. -/
instance Catalog.decidableValid (limits : Limits) (catalog : Catalog) : Decidable (catalog.Valid limits) :=
  inferInstanceAs (Decidable (catalog.supported limits = true))

/-- A database with the catalog and no rows at any position. Show its admission
({lit}`Catalog.emptyDatabase_conforms`), including catalog validity, separately. -/
def Catalog.emptyDatabase (catalog : Catalog) : Database :=
  { catalog, rows := catalog.map fun _ => [] }

/-- Append the supplied cells and preserve the physical rowid. An empty list
leaves the row unchanged. This primitive applies no affinity or width checks. -/
def Row.appendValues (row : Row) (values : List Value) : Row :=
  { row with values := row.values ++ values }

/-- For every row, retain its rowid and select cells in requested-name order. A
name selects the first column with the same folded name, as SQLite's name lookup
does; return {name}`Option.none` when the column or cell is absent. Repeated
names repeat their selected cells. -/
def Table.project (table : Table) (names : List Identifier) : List (Int × List (Option Value)) :=
  table.rows.map fun row => (row.rowid, names.map fun name => do
    let index ← columnPosition table.shape.columns name
    row.values[index]?)

/-! The facts of an admitted database (ADR 0022, D1 and D2). Each fact is an atom: one fact
about one table, or about the whole database. {lit}`Database.Admitted` bundles them. It describes
every database that SQLite can reach, also through a pragma or a file that bypasses the declared
constraints, so it says nothing about NOT NULL, CHECK or the keys; {lit}`Database.Valid` adds them.
The checks that decide each atom are in {lit}`DatabaseFactChecksLaws`. -/


/-- For the given property of a table at a catalog position and the given database: at every
position at which {name}`Database.table` gives a table, the property holds for that position
and table. Positions that hold an index, view or trigger, and positions past the end, impose nothing,
so a database without tables satisfies every such property. -/
def Database.EveryTable (property : Nat → Table → Prop) (database : Database) : Prop :=
  ∀ position table, database.table position = some table → property position table

/-- For the given rowid, require both signed 64-bit bounds:
* It is at least negative two to the power 63.
* It is less than two to the power 63. -/
def validRowid (rowid : Int) : Prop := -(2 ^ 63 : Int) ≤ rowid ∧ rowid < 2 ^ 63

/-- For the given columns and row: for every position at which both a column and a
cell exist, the cell equals {name}`Value.store` of itself with the column's affinity.
Positions without a column or without a cell impose nothing. SQLite stores every
value that it writes in this form, so every database that SQLite reaches meets it
(ADR 0012, amendment 1, question 5). -/
def Row.Stored (columns : List CatalogColumn) (row : Row) : Prop :=
  ∀ (position : Nat) (column : CatalogColumn) (value : Value),
    columns[position]? = some column → row.values[position]? = some value →
    Value.store column.affinity value = value

/-- For the given rowid alias and row: when the table has a rowid alias at a position,
the row's cell there is the integer rowid of the row. Without an alias it requires
nothing. SQLite stores an alias as the rowid itself, so every database that SQLite reaches
meets it (ADR 0012, amendment 4, slice 5b). -/
def Row.Aliased (alias : Option Nat) (row : Row) : Prop :=
  ∀ position, alias = some position → row.values[position]? = some (.integer row.rowid)

/-- For the given table: no two of its rows have the same rowid. A table with at most one row
satisfies it. -/
def Table.RowidsDistinct (table : Table) : Prop := (table.rows.map Row.rowid).Nodup

/-- For the given table: the rowid of every row satisfies {name}`validRowid`. A table without
rows satisfies it. -/
def Table.RowidsInRange (table : Table) : Prop := ∀ row ∈ table.rows, validRowid row.rowid

/-- For the given table: every row has exactly one cell for each column of the table's
catalog entry, no fewer and no more. A table without rows satisfies it. -/
def Table.RowsWide (table : Table) : Prop :=
  ∀ row ∈ table.rows, row.values.length = table.shape.columns.length

/-- For the given table: every row is {name}`Row.Stored` for the table's columns. A table
without rows satisfies it. -/
def Table.RowsStored (table : Table) : Prop := ∀ row ∈ table.rows, row.Stored table.shape.columns

/-- For the given table: every row is {name}`Row.Aliased` for the table's rowid alias. A table
without rows, or without a rowid alias, satisfies it. -/
def Table.RowsAliased (table : Table) : Prop := ∀ row ∈ table.rows, row.Aliased table.shape.rowidAlias

/-- The facts of one admitted table, one field for each. A lemma about a write to one table
takes this bundle; {name}`Database.EveryTable` gives each fact for every table. -/
structure Table.Admitted (table : Table) : Prop where
  /-- The table satisfies {name}`Table.RowidsDistinct`: no two rows share a rowid. -/
  rowidsDistinct : table.RowidsDistinct
  /-- The table satisfies {name}`Table.RowidsInRange`: each rowid is a signed 64-bit integer. -/
  rowidsInRange : table.RowidsInRange
  /-- The table satisfies {name}`Table.RowsWide`: each row has one cell for each column. -/
  rowsWide : table.RowsWide
  /-- The table satisfies {name}`Table.RowsStored`: each cell is in its stored form. -/
  rowsStored : table.RowsStored
  /-- The table satisfies {name}`Table.RowsAliased`: a rowid alias cell is the rowid. -/
  rowsAliased : table.RowsAliased

/-- For the given database, require both:
* {lit}`rows` has exactly one entry for each catalog object.
* At every position without a table (an index, view, trigger, or past the end), the stored row
  list is empty. -/
def Database.RowsShaped (database : Database) : Prop :=
  database.rows.length = database.catalog.length ∧
    ∀ position, database.catalog.tableAt position = none → database.rows.getD position [] = []

/-- For the given database: every table satisfies {name}`Table.RowidsDistinct`. -/
-- The Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.RowidsDistinct (database : Database) : Prop := database.EveryTable fun _ table => table.RowidsDistinct

/-- For the given database: every table satisfies {name}`Table.RowidsInRange`. -/
-- The Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.RowidsInRange (database : Database) : Prop := database.EveryTable fun _ table => table.RowidsInRange

/-- For the given database: every table satisfies {name}`Table.RowsWide`. -/
-- The Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.RowsWide (database : Database) : Prop := database.EveryTable fun _ table => table.RowsWide

/-- For the given database: every table satisfies {name}`Table.RowsStored`. -/
-- The Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.RowsStored (database : Database) : Prop := database.EveryTable fun _ table => table.RowsStored

/-- For the given database: every table satisfies {name}`Table.RowsAliased`. -/
-- The Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.RowsAliased (database : Database) : Prop := database.EveryTable fun _ table => table.RowsAliased

/-- The facts of an admitted database under a profile, one field for each atom. It holds for
every database that SQLite can reach, also one whose declared constraints fail, and it is the
notion that admits a database (ADR 0012, decision 5). It requires nothing of NOT NULL, CHECK,
the keys or the foreign keys. -/
structure Database.Admitted (profile : Profile) (database : Database) : Prop where
  /-- The catalog satisfies {name}`Catalog.Valid` under the profile's limits. -/
  catalogSupported : database.catalog.Valid profile.limits
  /-- The database satisfies {name}`Database.RowsShaped`. -/
  rowsShaped : database.RowsShaped
  /-- The database satisfies {name}`Database.RowidsDistinct`. -/
  rowidsDistinct : database.RowidsDistinct
  /-- The database satisfies {name}`Database.RowidsInRange`. -/
  rowidsInRange : database.RowidsInRange
  /-- The database satisfies {name}`Database.RowsWide`. -/
  rowsWide : database.RowsWide
  /-- The database satisfies {name}`Database.RowsStored`. -/
  rowsStored : database.RowsStored
  /-- The database satisfies {name}`Database.RowsAliased`. -/
  rowsAliased : database.RowsAliased

/-- For the given profile, catalog and database, require both:
* The database's catalog is the given catalog.
* The database satisfies {name}`Database.Admitted` under the profile. -/
def Conforms (profile : Profile) (catalog : Catalog) (database : Database) : Prop :=
  database.catalog = catalog ∧ database.Admitted profile

/-- The unique keys of the table at the position in the database's catalog
({name}`Catalog.uniqueKeys`), which every write to it keeps unique. -/
def Database.keys (database : Database) (target : Nat) (table : Table) : List UniqueKey :=
  database.catalog.uniqueKeys target table.shape

/-! Storage and rowid tests shared by write admission and database checks. -/

namespace LiteralData

/-- Whether a value is in the stored form of an affinity: {name}`Value.store` keeps it.
This is the form of every cell that SQLite stores ({name}`Row.Stored`).
For example, the integer 5 already has the stored form for INTEGER affinity. -/
def storedForm (affinity : Affinity) (value : Value) : Bool := Value.store affinity value == value

/-- Whether the rows of the table have distinct rowids. A write whose result has two rows
with one rowid fails, as SQLite's unique constraint of a rowid alias fails: only an
explicit alias value can repeat a rowid. -/
def rowidsDistinct (table : Table) : Bool := decide (table.rows.map Row.rowid).Nodup

/-- Integer order is transitive, so adjacent comparisons suffice for sorting. -/
private theorem idOrderTrans (a b c : Int) :
    decide (a ≤ b) → decide (b ≤ c) → decide (a ≤ c) := by
  simp only [decide_eq_true_eq]
  exact Int.le_trans

/-- For any list of rowids, strict increase after sorting is equivalent to having
no duplicates. Sorting preserves multiplicities and puts equal keys next to each other. -/
private theorem distinctSorted (ids : List Int) :
    Bags.adjacent (fun a b => decide (a < b))
      (Bags.sortIfNeeded (fun a b => decide (a ≤ b)) ids) = true ↔ ids.Nodup := by
  have strict (a b c : Int) : decide (a < b) → decide (b < c) → decide (a < c) := by
    simp only [decide_eq_true_eq]
    exact Int.lt_trans
  have total (a b : Int) : (decide (a ≤ b) || decide (b ≤ a)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Int.le_total a b
  rw [Bags.sortIfNeeded_eq idOrderTrans, Bags.adjacent_iff_pairwise strict,
    ← (List.mergeSort_perm ids (fun a b => decide (a ≤ b))).nodup_iff, List.Nodup]
  simp only [decide_eq_true_eq]
  refine ⟨fun h => h.imp (fun lt => Int.ne_of_lt lt), fun h => ?_⟩
  exact List.Pairwise.imp₂ (fun _ _ le ne => by have := of_decide_eq_true le; omega)
    (List.pairwise_mergeSort idOrderTrans total ids) h

/-- Compiled version of {name}`rowidsDistinct`. Check for strict increase in sorted
rowids. For example, two copies of rowid 1 fail the test even if they start far apart.
Use {name}`rowidsDistinct` in proofs. -/
def rowidsDistinctFast (table : Table) : Bool :=
  Bags.adjacent (fun a b => decide (a < b))
    (Bags.sortIfNeeded (fun a b => decide (a ≤ b)) (table.rows.map Row.rowid))

/-- For every table, {name}`rowidsDistinct` and {name}`rowidsDistinctFast` agree.
Apply the sorted list criterion to the rowids. -/
@[csimp] theorem rowidsDistinct_eq_fast : @rowidsDistinct = @rowidsDistinctFast := by
  funext table
  apply Bool.eq_iff_iff.mpr
  rw [rowidsDistinct, decide_eq_true_eq, rowidsDistinctFast, distinctSorted]

end LiteralData

/-! Declared type text: SQLite's affinity of a declared type, the type that SQLite reports
for it, and whether it makes a primary key an alias for the rowid. -/

/-- The standard type names that SQLite recognizes in a declared type, in capitals
({lit}`sqlite3StdType`). -/
def standardTypeNames : List String := ["ANY", "BLOB", "INT", "INTEGER", "REAL", "TEXT"]

/-- A declared type as SQLite keeps and reports it: a type that is exactly one of
{name}`standardTypeNames`, with ASCII case ignored, becomes that name in capitals
({lit}`sqlite3AddColumn`); any other type text stays as written, so {lit}`int` is
{lit}`INT` and {lit}`VarChar(10)` keeps its case. The frontend gives the type as SQLite's
tokens leave it: without a trailing {lit}`GENERATED ALWAYS`, and dequoted. -/
def reportedType : Option String → Option String
  | none => none
  | some text => some ((standardTypeNames.find? fun standard =>
      normalizeIdentifier standard == normalizeIdentifier text).getD text)

/-! The column types of a {lit}`STRICT` table (ADR 0014, D6): the six types that SQLite
admits, and which storage classes each stores. -/


/-- The strict type of a declared type as SQLite reports it ({lit}`reportedType`, which
writes the six names in capitals), or none for any other type, which a {lit}`STRICT` table
refuses. -/
def StrictType.ofReported : Option String → Option StrictType
  | some "INT" => some .int
  | some "INTEGER" => some .integer
  | some "REAL" => some .real
  | some "TEXT" => some .text
  | some "BLOB" => some .blob
  | some "ANY" => some .any
  | some _ | none => none

/-- Whether a column of the type stores the value, after the column's affinity applies:
NULL fits every type, {lit}`INT` and {lit}`INTEGER` take integers, {lit}`REAL` integers and
reals, {lit}`TEXT` text, {lit}`BLOB` blobs, and {lit}`ANY` every value (checked natively with
3.51.0). -/
def StrictType.fits : StrictType → Value → Bool
  | _, .null => true
  | .int, .integer _ | .integer, .integer _ => true
  | .real, .integer _ | .real, .real _ => true
  | .text, .text _ | .blob, .blob _ | .any, _ => true
  | .int, .real _ | .int, .text _ | .int, .blob _ | .integer, .real _ | .integer, .text _ | .integer, .blob _
  | .real, .text _ | .real, .blob _ | .text, .integer _ | .text, .real _ | .text, .blob _
  | .blob, .integer _ | .blob, .real _ | .blob, .text _ => false

/-- The name of a {lit}`STRICT` type in SQLite's messages ({lit}`sqlite3StdType`).
{assert}`StrictType.int.name = "INT"`. -/
def StrictType.name : StrictType → String
  | .int => "INT" | .integer => "INTEGER" | .real => "REAL" | .text => "TEXT" | .blob => "BLOB" | .any => "ANY"

/-! Column constraints that can be checked without evaluating SQL expressions. -/


/-- For the given table: in every row, at every position at which both a column and a cell
exist, a column with NOT NULL holds no NULL. Positions without a column or a cell impose
nothing; {name}`Table.RowsWide` excludes them. A table without rows satisfies it. -/
def Table.NotNull (table : Table) : Prop :=
  ∀ row ∈ table.rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
    table.shape.columns[position]? = some column → row.values[position]? = some value →
    column.notNull = true → value ≠ .null

/-- For the given table: in every row, at every position at which both a column and a cell
exist, the cell fits the column's {lit}`STRICT` type when the column has one
({name}`StrictType.fits`). A column without a strict type takes every value, and a table
without rows satisfies it. -/
def Table.TypesFit (table : Table) : Prop :=
  ∀ row ∈ table.rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
    table.shape.columns[position]? = some column → row.values[position]? = some value →
    column.strictType.all (·.fits value) = true

/-- For the given database: every table satisfies {name}`Table.NotNull`. -/
-- The public Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.NotNull (database : Database) : Prop := database.EveryTable fun _ table => table.NotNull

/-- For the given database: every table satisfies {name}`Table.TypesFit`. -/
-- The public Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.TypesFit (database : Database) : Prop := database.EveryTable fun _ table => table.TypesFit

/-! A supplied parent comparison for every foreign-key declaration. The mapping is total:
omitting a comparison means a missing target, rather than omitting the declaration. Row facts
can keep a mapping after a supporting index is removed; schema facts check current selection. -/


/-- The parent comparison for each child position and foreign-key declaration. Located targets
select the child columns for both NULL tests and comparison, including repeated columns.
Missing or mismatched targets use the declaration columns for NULL tests. Use
{lit}`Catalog.foreignKeyMapping` for current choices. Return {lean}`ParentLink.missing` for a
missing comparison; only NULL child keys then satisfy it. Catalog edits that move tables
require explicit transport of the positions. -/
structure ForeignKeyMapping where
  /-- The supplied parent target and comparison for a child position and declaration. -/
  parent : Nat → ForeignKey → ParentLink

/-- The mapping selected by the catalog's existing parent-key rules, including column order
and repeated columns. No independent selection algorithm is used. -/
def Catalog.foreignKeyMapping (catalog : Catalog) : ForeignKeyMapping :=
  ⟨fun _ key => catalog.parentLink key⟩

/-- The supplied link for a declared key. Parent selection supplies the located comparison
and its NULL-test projection; the original declaration supplies the fallback for an absent
comparison. The child position and declaration remain unchanged. -/
def ForeignKeyMapping.link (mapping : ForeignKeyMapping) (child : Nat) (key : ForeignKey) : ForeignKeyLink :=
  { child, key, parent := mapping.parent child key }

/-- Whether a parent target has a selected comparison. Missing tables and unsupported parent
keys return {lean}`false`. -/
def ParentLink.isLocated : ParentLink → Bool
  | .located .. => true
  | .missing | .mismatch _ => false

/-- Move a parent target with the supplied position map. Missing targets stay missing;
comparison column positions stay unchanged. Use {lean}`keptBelow []` for no removed positions. -/
def ParentLink.transport (move : Nat → Nat) : ParentLink → ParentLink
  | .located position key => .located (move position) key
  | .mismatch position => .mismatch (move position)
  | .missing => .missing

end Belay.Sqlite.Model
