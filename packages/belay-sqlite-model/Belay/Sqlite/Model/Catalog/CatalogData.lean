module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The CHECK constraints and the generated columns of a table (ADR 0014, D2 and D5). A
CHECK is a condition over a row of its table, resolved once when the table is defined,
and the label that SQLite reports when the condition is false. Execution checks it on
every row that a write stores, after it computes the generated columns of the row. -/

namespace Belay.Sqlite.Model

/-- What a name token of the text of a CHECK constraint stands for. -/
inductive LabelTarget where
  /-- The table that holds the constraint, as the qualifier of a column. -/
  | table
  /-- The column at the position in the table. -/
  | column (position : Nat)
  deriving Repr, DecidableEq

/-- One name token of the text of a CHECK constraint that the resolver bound to the table or to a column
of it. The bytes {lit}`start` to {lit}`stop` of the text are the token as written, with its quotes. -/
structure LabelName where
  /-- The first byte of the token in the text. -/
  start : Nat
  /-- The byte after the token in the text. -/
  stop : Nat
  /-- How the token was quoted. -/
  quote : Syntax.QuoteKind
  /-- What the token stands for. -/
  target : LabelTarget
  deriving Repr, DecidableEq

/-- The source text of an unnamed CHECK constraint with the tokens that name the table or a column.
SQLite keeps the text, and a rename of the table or of a column rewrites these tokens in it; the label
that SQLite reports is the dequoted text ({lit}`CHECK constraint failed: label`). -/
structure CheckText where
  /-- The text between the parentheses, without outer white space. -/
  text : String
  /-- The name tokens of the text that name the table or a column, in text order. -/
  names : List LabelName
  deriving Repr, DecidableEq

/-- One CHECK constraint: its condition over a row of the table and the label of
{lit}`CHECK constraint failed: label`. For example, {lit}`CHECK (a > 0)` on the first
column has the condition {lean}`Resolved.Expr.compare .gt none (.column 0) (.literal (.integer 0))`
and the label {lit}`a > 0`. -/
structure CheckConstraint where
  /-- The condition over the row, resolved as a {lit}`WHERE` condition of the table. -/
  condition : Resolved.Expr
  /-- The label that SQLite reports when the condition is false. -/
  label : String
  /-- The source text of the constraint, or none when a {lit}`CONSTRAINT name` gives the label. -/
  source : Option CheckText := none
  deriving Repr, DecidableEq

/-- How a generated column is computed: its expression over a row of the table and whether
it is {lit}`STORED`. For example, {lit}`b AS (a * 2)` on a table {lit}`(a, b)` has the expression
{lean}`Resolved.Expr.arithmetic .multiply (.column 0) (.literal (.integer 2))` and is
{lit}`VIRTUAL`. The model stores the values of both kinds, as they read the same (ADR 0014,
D5). -/
structure GeneratedColumn where
  /-- The expression over a row of the table. -/
  expression : Resolved.Expr
  /-- Whether the column is {lit}`STORED`; false for {lit}`VIRTUAL`. -/
  stored : Bool
  deriving Repr, DecidableEq

/-! The DEFAULT of a catalog column after resolution (ADR 0013, decision D3). Resolution of
CREATE TABLE and ADD COLUMN evaluates a written default once and stores the values that
INSERT and ADD COLUMN use, with the default's source text, so the catalog does not hold
the pre-resolution syntax and execution does not evaluate it again. -/


/-- The value that an INSERT gives a column whose value it omits, before the column's
affinity applies: a value, or SQLite's {lit}`hex literal too big: %s` preparation error,
which SQLite reports when it prepares the INSERT, not when it creates the table. -/
inductive DefaultInsert where
  /-- The default's value before affinity, for example {lean}`DefaultInsert.value (.integer 7)`. -/
  | value (value : Value)
  /-- An oversized hexadecimal literal, with its text as written. -/
  | hexLiteralTooBig (text : String)
  deriving Repr, DecidableEq

/-- What a default is: a literal with the value that INSERT uses and the value that old
rows read after ADD COLUMN, which SQLite computes by different paths (for example
{lit}`TEXT DEFAULT 1.50` inserts {lit}`1.5` and reads back {lit}`1.50`); a negated boolean, a resolved scalar expression, or a clock keyword
such as {lit}`CURRENT_TIMESTAMP`, whose value is the statement's clock. -/
inductive DefaultForm where
  /-- A literal default: its INSERT value, and its read-back value for old rows, already
  stored with the column's affinity. -/
  | literal (insert : DefaultInsert) (readBack : Value)
  /-- A time keyword default. -/
  | clock (keyword : TimeKeyword)
  /-- A resolved expression to evaluate at insertion. For example, {lit}`datetime('now')` keeps its date range check. Use {name}`DefaultForm.literal` for literals. -/
  | expression (term : Resolved.Expr)
  /-- The operand of {lit}`DEFAULT (NOT TRUE)` or {lit}`DEFAULT (NOT FALSE)`.
  SQLite rejects both on a populated table during ADD COLUMN, even though their values are fixed. -/
  | negatedBoolean (operand : Bool)
  deriving Repr, DecidableEq

/-- A resolved column default with the source text that {lit}`sqlite_schema` shows, the
text after {lit}`DEFAULT` without the parentheses of the DEFAULT production. For example,
{lean}`({ form := .literal (.value (.integer 7)) (.integer 7), sourceText := "7" } : ColumnDefault)`
is {lit}`DEFAULT 7` of an INTEGER column. -/
structure ColumnDefault where
  /-- The resolved values of the default. -/
  form : DefaultForm
  /-- The default's spelling as written. -/
  sourceText : String
  deriving DecidableEq

/-- Print a default as a constructor application, so that generated nested catalog terms
keep valid Lean indentation when the form spans several lines. -/
instance : Repr ColumnDefault where
  reprPrec value prec := Repr.addAppParen
    ("Belay.Sqlite.Model.ColumnDefault.mk " ++ reprArg value.form ++ " " ++ reprArg value.sourceText) prec

/-! The foreign keys of a table (ADR 0014, D2 as amended). The catalog keeps them because
{lit}`PRAGMA foreign_key_list` reports them, and the writes check them when foreign keys are on
(ADR 0018, D4). -/


/-- One foreign key: the referenced table as written, the positions of its columns in the
table, the referenced columns as written (empty without a column list, which SQLite
reports as NULL), its actions, and whether it is deferred. -/
structure ForeignKey where
  /-- The referenced table, as written. -/
  table : Identifier
  /-- The positions of the columns of the key in its table, in written order. -/
  columns : List Nat
  /-- The referenced columns as written; empty without a column list. -/
  referenced : List Identifier
  /-- The {lit}`ON DELETE` action. -/
  onDelete : Syntax.ForeignKeyAction
  /-- The {lit}`ON UPDATE` action. -/
  onUpdate : Syntax.ForeignKeyAction
  /-- Whether the key is {lit}`DEFERRABLE INITIALLY DEFERRED`, which SQLite checks at
  {lit}`COMMIT`; {lean}`false` for an immediate key. -/
  deferred : Bool := false
  deriving Repr, DecidableEq

/-! The keys of tables and indexes (ADR 0014, D1): key terms, which are columns or
expressions over a row, the key terms of an index with their sort orders and its filter,
and the unique keys that writes keep. The catalog stores the indexes; execution compares
rows on the unique keys ({lit}`LiteralData.keyEqual`). -/


/-- One term of a key (ADR 0014, D1): a column of the table, or an expression over the
table's row. For example {lean}`KeyTerm.column 0` is the first column. -/
inductive KeyTerm where
  /-- The column at a table position. -/
  | column (position : Nat)
  /-- An expression over the row; it reads no clock and calls no JSON function. -/
  | expression (value : Resolved.Expr)
  deriving Repr, DecidableEq

/-- The positions that a term reads, below the width of the table. -/
def KeyTerm.reads (width : Nat) : KeyTerm → List Nat
  | .column position => [position]
  | .expression value => value.reads width

/-- One key term with its sort order and its collation (ADR 0014, D3), under which two
values of the term are equal. The sort order changes no result that the model observes;
the catalog keeps it to describe an index. -/
structure IndexKey where
  /-- The term. -/
  term : KeyTerm
  /-- Whether the term is {lit}`DESC`; {lean}`false` for {lit}`ASC` or no order. -/
  descending : Bool := false
  /-- The collation of the term; {lit}`BINARY` without one. -/
  collation : Collation := .binary
  deriving Repr, DecidableEq

/-- One index entry: the catalog position of its table, its key terms, whether it is
unique, and its {lit}`WHERE` filter, none for an index of every row. -/
structure CatalogIndex where
  /-- The catalog position of the indexed table. -/
  table : Nat
  /-- The key terms in key order. -/
  keys : List IndexKey
  /-- Whether the index requires unique keys. -/
  unique : Bool
  /-- The filter of a partial index, over the table's row; none for a full index. -/
  filter : Option Resolved.Expr := none
  /-- Whether the text of the index spells every column name as the column is declared, with no double
  quote; the default describes an index written that way. -/
  exactNames : Bool := true
  deriving Repr, DecidableEq

/-- One unique key of a table: its terms with their collations, and the filter of a partial
unique index, none for a key of every row. Two rows conflict on it when the filter is true
for both and every term is equal under its collation ({lit}`LiteralData.keyEqual`). -/
structure UniqueKey where
  /-- The terms in key order. -/
  terms : List IndexKey
  /-- The filter of a partial unique index; none for a key of every row. -/
  filter : Option Resolved.Expr := none
  deriving Repr, DecidableEq

/-- The column positions of a key of columns without filter, the only keys that an
{lit}`ON CONFLICT` target can name; none for any other key. -/
def UniqueKey.columns? (key : UniqueKey) : Option (List Nat) :=
  if key.filter.isSome then none
  else key.terms.mapM fun key => match key.term with
    | .column position => some position
    | .expression _ => none

/-- The positions below the width that the key's terms and filter read. -/
def UniqueKey.reads (width : Nat) (key : UniqueKey) : List Nat :=
  (key.terms.flatMap (·.term.reads width) ++ (key.filter.map (·.reads width)).getD []).eraseDups

/-- The unique key of a unique index. -/
def CatalogIndex.uniqueKey (index : CatalogIndex) : UniqueKey :=
  { terms := index.keys, filter := index.filter }

/-- Whether an index is admitted for a table of the width: at least one key term, column
terms below the width, and expression terms and the filter that read only columns below
the width. A column may appear in two terms, as SQLite allows. -/
def CatalogIndex.supported (index : CatalogIndex) (width : Nat) : Bool :=
  let positions := index.keys.filterMap fun key => match key.term with
    | .column position => some position
    | .expression _ => none
  !index.keys.isEmpty && positions.all (· < width) &&
    index.keys.all (fun key => match key.term with
      | .column _ => true
      | .expression value => value.readsBelow width) &&
    index.filter.all (·.readsBelow width)

/-! The catalog records the declared type so writes can enforce STRICT column constraints. -/


/-- The type of a column of a {lit}`STRICT` table. For example, {lit}`a INTEGER` in a
{lit}`STRICT` table has {lean}`StrictType.integer`. -/
inductive StrictType where
  /-- {lit}`INT`. -/
  | int
  /-- {lit}`INTEGER`. -/
  | integer
  /-- {lit}`REAL`. -/
  | real
  /-- {lit}`TEXT`. -/
  | text
  /-- {lit}`BLOB`. -/
  | blob
  /-- {lit}`ANY`: every value, stored as written, without affinity. -/
  | any
  deriving Repr, DecidableEq

/-! The triggers of the catalog (ADR 0018, D5). SQLite keeps a trigger's text and prepares its
statements when a write that runs it is prepared, against the catalog at that point, so the
catalog keeps the trigger as written; each write resolves the triggers that it may run. -/


/-- One trigger as written: the table that it is on, as written, its time and event, its
{lit}`WHEN` condition, none without one, and the statements of its body. Its name is the name
of its catalog object. -/
structure CatalogTrigger where
  /-- The table of {lit}`ON table`, as written. -/
  table : Identifier
  /-- {lit}`BEFORE` or {lit}`AFTER`. -/
  time : Syntax.TriggerTime
  /-- {lit}`INSERT`, {lit}`UPDATE [OF columns]` or {lit}`DELETE`. -/
  event : Syntax.TriggerEvent
  /-- The {lit}`WHEN` condition; none without one. -/
  condition : Option Syntax.Expr := none
  /-- The statements of the body, in order. -/
  body : List Syntax.BodyStatement
  /-- TEMP triggers can reference a different catalog or remain unbound after a schema reload. -/
  temporary : Bool := false
  /-- The written qualifier of the ON target, independent of its binding on this connection. -/
  targetSchema : Option Identifier := none
  deriving Repr, DecidableEq

/-! The objects of the catalog that name resolution reads and updates. Tables, views and indexes share
one namespace, as in {lit}`sqlite_schema`, and triggers have one of their own. Names keep their case as written;
lookup compares SQLite's ASCII-folded form ({name}`Belay.Sqlite.Model.Identifier.sameName`).
Columns keep their declared type text. The function {lit}`affinityOf` below computes the affinity from it. -/


/-- One catalog column. Supply the name and declared type as written; omit the
constraint fields for a nullable column without a default. -/
structure CatalogColumn where
  /-- The column name as written, for example {lit}`Id`. -/
  name : Identifier
  /-- The declared type text, or {lean}`(none : Option String)` for no type. -/
  declaredType : Option String
  /-- Whether the column declares NOT NULL. -/
  notNull : Bool := false
  /-- The {lit}`ON CONFLICT` algorithm of the NOT NULL constraint; ABORT without one. -/
  notNullAlgorithm : ConflictAlgorithm := .abort
  /-- The resolved DEFAULT with its source spelling ({name}`ColumnDefault`); omit it for no
  default. -/
  defaultValue : Option ColumnDefault := none
  /-- The collation of the column ({lit}`COLLATE name`); {lit}`BINARY` without one (ADR 0014,
  D3). -/
  collation : Collation := .binary
  /-- A written COLLATE clause affects record transfer even when it names
  the default BINARY collation. -/
  explicitCollation : Bool := false
  /-- The CHECK constraints of the column definition, in written order; omit them for none
  (ADR 0014, D2). -/
  checks : List CheckConstraint := []
  /-- The foreign keys of the column's {lit}`REFERENCES` constraints, in written order; omit
  them for none (ADR 0014, D2). -/
  foreignKeys : List ForeignKey := []
  /-- How the column is generated; omit it for a column that is not generated (ADR 0014,
  D5). -/
  generated : Option GeneratedColumn := none
  /-- The type of the column in a {lit}`STRICT` table; omit it for a column of another table
  (ADR 0014, D6). -/
  strictType : Option StrictType := none
  deriving Repr, DecidableEq

/-- One table entry. Keys are lists of column positions. Use
{lean}`(none : Option Nat)` for {name}`CatalogTable.rowidAlias` when no column is
an alias for the rowid. -/
structure CatalogTable where
  /-- The columns in table order. -/
  columns : List CatalogColumn
  /-- The primary-key column positions in key order; empty for no primary key. -/
  primaryKey : List Nat := []
  /-- The position of the column that is an alias for the rowid, if any. -/
  rowidAlias : Option Nat := none
  /-- Whether the rowid alias uses {lit}`AUTOINCREMENT`. Leave this false for an ordinary
  {lit}`INTEGER PRIMARY KEY`, which can reuse the largest deleted rowid. -/
  autoIncrement : Bool := false
  /-- Whether SQLite's implicit key index of the primary key is descending: the key is
  declared {lit}`PRIMARY KEY DESC` on its column and has no earlier UNIQUE constraint of
  the same column, whose ascending index SQLite keeps. Use {lean}`false` for any other key. -/
  primaryKeyDescending : Bool := false
  /-- The {lit}`ON CONFLICT` algorithm of the primary key, none without the clause. -/
  primaryKeyAlgorithm : Option ConflictAlgorithm := none
  /-- The column positions of each UNIQUE constraint, in written order. -/
  uniqueKeys : List (List Nat) := []
  /-- The number of keys of {name}`CatalogTable.uniqueKeys` whose index SQLite creates before
  the index of the primary key, which numbers the indexes {lit}`sqlite_autoindex_t_N` in that
  order: the UNIQUE constraints written before the PRIMARY KEY. Use {lean}`0` when the primary
  key comes first or has no index. -/
  uniqueBeforePrimary : Nat := 0
  /-- The {lit}`ON CONFLICT` algorithm of each UNIQUE constraint, in the order of
  {lit}`uniqueKeys`, none without the clause; a constraint without an entry has none. -/
  uniqueAlgorithms : List (Option ConflictAlgorithm) := []
  /-- Whether the table is {lit}`WITHOUT ROWID` (ADR 0014, D4): it has no rowid, its rows
  are in primary-key order, and its key columns are NOT NULL. -/
  withoutRowid : Bool := false
  /-- Whether the table is {lit}`STRICT` (ADR 0014, D6): each column has a
  {name}`CatalogColumn.strictType`. -/
  strict : Bool := false
  /-- The CHECK constraints of the table constraints, in written order; omit them for none
  (ADR 0014, D2). The CHECK constraints of a column are in {name}`CatalogColumn.checks`. -/
  checks : List CheckConstraint := []
  /-- The foreign keys of the {lit}`FOREIGN KEY` table constraints, in written order; omit them
  for none. Those of a column are in {name}`CatalogColumn.foreignKeys`. -/
  foreignKeys : List ForeignKey := []
  /-- The positions of the columns whose definition has a {lit}`UNIQUE` constraint. SQLite flags such a
  column, and each column of a {lit}`PRIMARY KEY`, so that it cannot be dropped; a column in a table-level
  {lit}`UNIQUE (a)` has no flag. The keys themselves are in {name}`CatalogTable.uniqueKeys`. -/
  inlineUnique : List Nat := []
  /-- Whether the stored text of the table spells every column name of its table-level keys, foreign keys
  and generated columns as the column is declared, with no double quote. SQLite
  prints the written spelling in the error of a dropped column that these still name, so the model prints
  the declared name only when this is true. -/
  exactNames : Bool := true
  /-- Whether a column rename wrote a quoted name into the text of the table or of its indexes, so that the
  spelling of the stored text is no longer the declared name. -/
  quotedRename : Bool := false
  deriving Repr, DecidableEq

/-- Every foreign key of the table in the order in which SQLite creates them: those of each
column in column order, then those of the table constraints. {lit}`PRAGMA foreign_key_list`
numbers them in the reverse order. -/
def CatalogTable.allForeignKeys (table : CatalogTable) : List ForeignKey :=
  table.columns.flatMap (·.foreignKeys) ++ table.foreignKeys

/-- Every CHECK constraint of the table: those of each column in column order, then those
of the table constraints. This is SQLite's order of the constraints in the text of
{lit}`CREATE TABLE`, which gives the column definitions before the table constraints; ADD
COLUMN writes its column after the last column definition, so its constraints come before
those of the table constraints too. When several CHECK constraints fail for a row, SQLite
names the first of this list (SQLite 3.51, measured with the {lit}`sqlite3` shell). -/
def CatalogTable.allChecks (table : CatalogTable) : List CheckConstraint :=
  table.columns.flatMap (·.checks) ++ table.checks

/-- A view's unresolved SELECT and its indexed subqueries. Each use resolves these
names against the current catalog. Use {lean}`(none : Option (List Identifier))`
to derive output names, as in {lit}`CREATE VIEW v AS SELECT x FROM t`.
The body may refer to a table that does not yet exist. -/
structure CatalogView where
  /-- Explicit output names, or none to derive them from the SELECT. -/
  columns : Option (List Identifier) := none
  /-- The SELECT root as written, with no enclosing query. -/
  query : Syntax.Subquery
  /-- The root's indexed expression, source, compound and WITH queries. -/
  subqueries : List Syntax.Subquery := []
  deriving Repr, DecidableEq

/-- The kind and content of one catalog object. -/
inductive CatalogEntry where
  /-- A table. -/
  | table (table : CatalogTable)
  /-- An unresolved view, without stored rows. -/
  | view (view : CatalogView)
  /-- An index. -/
  | index (index : CatalogIndex)
  /-- A trigger (ADR 0018, D5). Triggers have a namespace of their own. -/
  | trigger (trigger : CatalogTrigger)
  deriving Repr, DecidableEq

/-- One named catalog object. The name is kept as written; lookup folds it. -/
structure CatalogObject where
  /-- The object name as written. -/
  name : Identifier
  /-- The object's kind and content. -/
  entry : CatalogEntry
  deriving Repr, DecidableEq

/-- The catalog: all objects in creation order. Positions are list indexes.
{lean}`([] : Catalog)` is the empty catalog. -/
abbrev Catalog := List CatalogObject

/-- The first position whose element satisfies the test, with the element. -/
def findPosition (test : α → Bool) : List α → Option (Nat × α)
  | [] => none
  | item :: rest => if test item then some (0, item) else
      (findPosition test rest).map fun (position, found) => (position + 1, found)

/-- Whether the entry is a trigger. -/
def CatalogEntry.isTrigger : CatalogEntry → Bool
  | .trigger _ => true
  | .table _ | .view _ | .index _ => false

/-- Whether the object is a trigger, whose name is in a namespace of its own. -/
def CatalogObject.isTrigger (object : CatalogObject) : Bool := object.entry.isTrigger

/-- The first table, view or index whose folded name equals the given name's folded
form. These objects share one namespace; triggers have their own namespace. -/
def Catalog.find (catalog : Catalog) (name : Identifier) : Option (Nat × CatalogObject) :=
  findPosition (fun object => object.name.sameName name && !object.isTrigger) catalog

/-- The first object with the folded name, when it is a table: its position and entry. -/
def Catalog.findTable (catalog : Catalog) (name : Identifier) : Option (Nat × CatalogTable) :=
  match catalog.find name with
  | some (position, { entry := .table table, .. }) => some (position, table)
  | some (_, { entry := .view _, .. }) | some (_, { entry := .index _, .. })
  | some (_, { entry := .trigger _, .. }) => none
  | none => none

/-- The columns of the table with the name in the catalog, in table order, or
{lean}`(none : Option (List CatalogColumn))` when no table has the name. Use it to
state catalog requirements. -/
def Catalog.columnsOf (catalog : Catalog) (name : Identifier) : Option (List CatalogColumn) :=
  (catalog.findTable name).map (·.2.columns)

/-- The position of the first column whose folded name equals the folded given name. -/
def columnPosition (columns : List CatalogColumn) (name : Identifier) : Option Nat :=
  (findPosition (fun column => column.name.sameName name) columns).map Prod.fst

/-! Removing catalog objects changes the positions of survivors and their references to each other. -/


/-- The number of positions below the position that the drop keeps: the new position of a
kept object. For example, {lean}`keptBelow [1] 3 = 2`: dropping position 1 moves position 3
to position 2. A list with repeated positions counts each position once. -/
def keptBelow (positions : List Nat) (position : Nat) : Nat :=
  ((List.range position).filter fun below => !positions.contains below).length

/-- The entry with its catalog positions after the drop: an index names the new position
of its table ({name}`keptBelow`). Tables, views and triggers have no catalog positions. -/
def CatalogEntry.afterDrop (positions : List Nat) : CatalogEntry → CatalogEntry
  | .table shape => .table shape
  | .view definition => .view definition
  | .index found => .index { found with table := keptBelow positions found.table }
  | .trigger found => .trigger found

/-- The catalog without the objects at the positions, in catalog order, each kept object
with its catalog positions after the drop ({name}`CatalogEntry.afterDrop`). Positions past
the end change nothing, and {lean}`([] : List Nat)` keeps the catalog as it is. -/
def Catalog.drop (catalog : Catalog) (positions : List Nat) : Catalog :=
  (catalog.zipIdx.filter fun (_, position) => !positions.contains position).map fun (object, _) =>
    { object with entry := object.entry.afterDrop positions }

/-! Column declarations determine which conversions SQLite applies to stored values. -/


/-- Whether the characters of {lit}`needle` occur contiguously in {lit}`haystack`. -/
def containsChars (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | first :: rest => needle.isPrefixOf (first :: rest) || containsChars needle rest

/-- Whether {lit}`needle` occurs as a contiguous part of {lit}`haystack`. -/
def containsText (haystack needle : String) : Bool :=
  containsChars needle.toList haystack.toList

/-- SQLite's column affinity of a declared type ({lit}`datatype3.html`, section 3.1),
with ASCII case ignored, in the documented order (R-14349-34154):
1. The text contains {lit}`INT`: INTEGER (R-07051-38416).
2. Else it contains {lit}`CHAR`, {lit}`CLOB` or {lit}`TEXT`: TEXT (R-00243-07929).
3. Else it contains {lit}`BLOB`, or there is no type: BLOB (R-63063-00748).
4. Else it contains {lit}`REAL`, {lit}`FLOA` or {lit}`DOUB`: REAL (R-59153-45869).
5. Otherwise: NUMERIC. -/
def affinityOf : Option String → Affinity
  | none => .blob
  | some text =>
    let upper := String.ofList (text.toList.map Char.toUpper)
    if containsText upper "INT" then .integer
    else if ["CHAR", "CLOB", "TEXT"].any (containsText upper) then .text
    else if containsText upper "BLOB" then .blob
    else if ["REAL", "FLOA", "DOUB"].any (containsText upper) then .real
    else .numeric

/-! The functions over the catalog that resolution and execution share: column affinities,
unique keys, the changes of CREATE TABLE, CREATE INDEX, CREATE TRIGGER and ADD COLUMN, and the
names of the catalog's objects. The object types are in {lit}`CatalogObjects`. -/


/-- The affinity of a column from its declared type; {lit}`BLOB` for a {lit}`STRICT` table's {lit}`ANY`. -/
def CatalogColumn.affinity (column : CatalogColumn) : Affinity :=
  if column.strictType == some .any then .blob else affinityOf column.declaredType

/-- The key of the column positions of a table with the columns, without filter, each under
its column's collation: a primary key or UNIQUE constraint. -/
def UniqueKey.ofColumns (columns : List CatalogColumn) (positions : List Nat) : UniqueKey :=
  { terms := positions.map fun position =>
      { term := .column position, collation := (columns[position]?.map (·.collation)).getD .binary } }

/-- Each unique key of the table at a catalog position, in this order: the primary key
when there is one, the UNIQUE constraints, and the unique indexes on the table in
catalog order. SQLite keeps each of them as an index, and a write that makes two rows
equal on one of them fails. -/
def Catalog.uniqueKeys (catalog : Catalog) (position : Nat) (table : CatalogTable) : List UniqueKey :=
  ((if table.primaryKey.isEmpty then [] else [table.primaryKey]) ++ table.uniqueKeys).map
      (UniqueKey.ofColumns table.columns) ++
    catalog.filterMap fun object => match object.entry with
      | .index index => if index.table == position && index.unique then some index.uniqueKey else none
      | .table _ | .view _ | .trigger _ => none

/-- Add the table with the name at the end of the catalog, at position {lean}`catalog.length`, as
CREATE TABLE does. The resolver and the execution of CREATE TABLE both use it, so they agree. -/
def Catalog.createTable (catalog : Catalog) (name : Identifier) (table : CatalogTable) : Catalog :=
  catalog ++ [{ name, entry := .table table }]

/-- SQLite reserves this table name for the largest keys of AUTOINCREMENT tables. -/
def Catalog.sequenceName : Identifier := name! "sqlite_sequence"

/-- SQLite creates {lit}`sqlite_sequence(name,seq)` with two typeless columns and no keys.
Use this shape to restore an internal table even if its last owner was dropped. -/
def Catalog.sequenceTable : CatalogTable :=
  { columns := [{ name := name! "name", declaredType := none }, { name := name! "seq", declaredType := none }] }

/-- Whether to add a sequence table. SQLite creates it on the first
AUTOINCREMENT declaration and shares it across subsequent declarations. -/
def Catalog.needsSequence (catalog : Catalog) (table : CatalogTable) : Bool :=
  table.autoIncrement && (catalog.find sequenceName).isNone

/-- Append the user table, then the empty sequence table on the first AUTOINCREMENT.
Further automatic keys share that table. -/
def Catalog.createTableWithSequence (catalog : Catalog) (name : Identifier) (table : CatalogTable) : Catalog :=
  let created := catalog.createTable name table
  if created.needsSequence table then created.createTable sequenceName sequenceTable else created

/-- Append an unresolved view. This primitive stores names, so dropping an earlier
catalog object cannot leave stale positions in the view's definition. -/
def Catalog.createView (catalog : Catalog) (name : Identifier) (view : CatalogView) : Catalog :=
  catalog ++ [{ name, entry := .view view }]

/-- Find a named view and its catalog position. A table or index of that name gives
{lean}`(none : Option (Nat × CatalogView))`; trigger names are separate. -/
def Catalog.findView (catalog : Catalog) (name : Identifier) : Option (Nat × CatalogView) :=
  match catalog.find name with
  | some (position, { entry := .view view, .. }) => some (position, view)
  | some (_, { entry := .table _, .. }) | some (_, { entry := .index _, .. })
  | some (_, { entry := .trigger _, .. }) | none => none

/-- Add the index with the name at the end of the catalog, as CREATE INDEX does. -/
def Catalog.createIndex (catalog : Catalog) (name : Identifier) (index : CatalogIndex) : Catalog :=
  catalog ++ [{ name, entry := .index index }]

/-- Add the trigger with the name at the end of the catalog, as CREATE TRIGGER does
(ADR 0018, D5). -/
def Catalog.createTrigger (catalog : Catalog) (name : Identifier) (trigger : CatalogTrigger) : Catalog :=
  catalog ++ [{ name, entry := .trigger trigger }]

/-- The first trigger of the catalog whose folded name equals the folded given name, with its
position. -/
def Catalog.findTrigger (catalog : Catalog) (name : Identifier) : Option (Nat × CatalogTrigger) :=
  catalog.zipIdx.findSome? fun (object, position) => match object.entry with
    | .trigger trigger => if object.name.sameName name then some (position, trigger) else none
    | .table _ | .view _ | .index _ => none

/-- Append the column to the table at the position, keeping the table's name and every
other object, as ALTER TABLE ADD COLUMN does. A non-table or absent position is unchanged. The resolver and the execution of ADD COLUMN both use it. -/
def Catalog.addColumn (catalog : Catalog) (position : Nat) (column : CatalogColumn) : Catalog :=
  match catalog[position]? with
  | some { name, entry := .table table } =>
    catalog.set position { name, entry := .table { table with columns := table.columns ++ [column] } }
  | some { entry := .index _, .. } | some { entry := .view _, .. } | some { entry := .trigger _, .. } => catalog
  | none => catalog

/-- The folded names of the tables, views and indexes of the catalog, in catalog order; triggers have a
namespace of their own. -/
def Catalog.foldedNames (catalog : Catalog) : List (List UInt8) :=
  (catalog.filter (!·.isTrigger)).map fun object => object.name.folded

/-- The unique-names rule: no two tables, views or indexes of the catalog have the same folded name
({name}`Catalog.foldedNames` has no duplicate). Triggers are not in the list, so a trigger may
have the name of a table, and two triggers the same name. -/
def Catalog.NamesUnique (catalog : Catalog) : Prop := catalog.foldedNames.Nodup

/-- The affinity of the column at a position, or BLOB for a position outside the list. -/
def columnAffinity (columns : List CatalogColumn) (position : Nat) : Affinity :=
  (columns[position]?.map CatalogColumn.affinity).getD .blob

end Belay.Sqlite.Model
