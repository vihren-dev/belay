module

public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Ddl.PragmaRows
import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import Belay.Sqlite.Model.Resolution.Select.SelectResolution
import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan

public section

set_option doc.verso true

/-! The resolver represents PRAGMA results as queries with fixed column names. -/

namespace Belay.Sqlite.Model

/-- The query of the rows of a pragma with the names of its columns: each result column is
the cell at its position, and the query has no condition, order or window. -/
def pragmaQuery (rows : Resolved.PragmaRows) (names : List String) : Resolved.Query :=
  { sources := [{ kind := .inner, source := .pragma rows, condition := none }], filter := none,
    aggregate := false, groupBy := [], columns := (List.range names.length).map fun position => .scalar (.column position),
    names, orderBy := [], offset := 0, limit := none }

/-- The query of a setting: one row with the column of its name ({name}`Syntax.PragmaSetting.sqlName`),
1 when the setting is on and 0 when it is off. -/
def settingQuery (setting : Syntax.PragmaSetting) (on : Bool) : Resolved.Statement :=
  .query (pragmaQuery (.fixed 1 [[.integer (if on then 1 else 0)]]) [setting.sqlName]) []

/-- The query of a check pragma with the limit, for the table at the catalog position or for
every table: one column with the name of the pragma ({name}`Syntax.checkName`). -/
def checkQuery (quick : Bool) (limit : Nat) (table : Option Nat) : Resolved.Statement :=
  .query (pragmaQuery (.check quick limit table) [Syntax.checkName quick]) []

/-! Resolution of the {lit}`PRAGMA` statements (ADR 0018, D4; ADR 0019, D2). A setting with a
value changes the setting of the state. Every other pragma is a query over the rows of the
pragma ({name}`Belay.Sqlite.Model.Resolved.Source.pragma`), with the columns of SQLite's
pragma, and leaves the state as it is. -/

/-- The query of {lit}`PRAGMA foreign_key_check` for the table at the catalog position or for
every table, with the columns of {name}`foreignKeyCheckNames`. -/
def keyCheckQuery (table : Option Nat) : Resolved.Statement :=
  .query (pragmaQuery (.foreignKeyCheck table) foreignKeyCheckNames) []

/-- The prepare error {lit}`foreign key mismatch` of the table at the catalog position, as
{lit}`PRAGMA foreign_key_check` reports it: the error of the first foreign key in the order of
its {lit}`fkid` ({name}`childLinks`) whose parent table has no parent key
({name}`ParentLink.mismatch`, {name}`linkError`). A missing parent table is no error. -/
def Catalog.keyMismatch (catalog : Catalog) (position : Nat) : Option PrepareError :=
  (childLinks catalog.foreignKeyLinks position).findSome? fun link => match link.parent with
    | .mismatch _ => linkError catalog link
    | .located .. | .missing => none

/-- Resolve a pragma against the state:

* {lit}`PRAGMA foreign_keys = value` sets the setting outside a transaction and changes nothing
  inside one, as SQLite does ({name}`Resolved.Statement.setting`);
* {lit}`PRAGMA recursive_triggers = value` sets the setting also inside a transaction;
* the query of a setting is {name}`settingQuery` of its value in the state;
* {lit}`PRAGMA table_info(t)` is the query of {name}`Catalog.tableInfoRows`, and a name of SQLite's
  own tables that the catalog does not have is the restriction
  {name}`RestrictionKind.systemTable`;
* {lit}`PRAGMA foreign_key_list(t)` is the query of {name}`Catalog.foreignKeyListRows`;
* a check pragma is {name}`checkQuery` for every table, or for the named table; a name that
  the catalog does not have is SQLite's prepare error {lit}`no such table`, and a name of
  SQLite's own tables is the restriction {name}`RestrictionKind.systemTable`;
* {lit}`PRAGMA foreign_key_check` is {name}`keyCheckQuery`, for every table or for the named
  table, which is found as for a check pragma. A {lit}`foreign key mismatch`
  ({name}`Catalog.keyMismatch`) fails at prepare, before SQLite reads a row. Without a table
  name, SQLite reports the mismatch of the first table in the order of its schema hash table,
  so the mismatches of two or more tables are the restriction
  {name}`RestrictionKind.foreignKeyMismatchOrder`.

A named view has no stored table rows for check pragmas or foreign-key listing.
Its {lit}`table_info` metadata needs query expansion, so this function restricts it; the statement resolver
{lit}`resolveStatementPragma` expands the view first.
Every form except a setting with a value keeps the state. -/
def resolvePragma (state : ResolveState) : Syntax.Pragma → Except NodeRestriction (Resolved.Statement × ResolveState)
  | .setting .foreignKeys (some on) =>
    let foreignKeys := if state.saved.isSome then state.foreignKeys else on
    .ok (.setting .foreignKeys foreignKeys, { state with foreignKeys })
  | .setting .recursiveTriggers (some on) => .ok (.setting .recursiveTriggers on, { state with recursiveTriggers := on })
  | .setting setting none => .ok (settingQuery setting (state.setting setting), state)
  | .tableInfo table => match state.catalog.tableInfoRows table with
    | some rows => .ok (.query (pragmaQuery (.fixed tableInfoNames.length rows) tableInfoNames) [], state)
    | none => .error { path := [], kind := if (state.catalog.findView table).isSome then .subqueryHere else .systemTable }
  | .foreignKeyList table =>
    .ok (.query (pragmaQuery (.fixed foreignKeyListNames.length (state.catalog.foreignKeyListRows table))
      foreignKeyListNames) [], state)
  | .check quick limit none => .ok (checkQuery quick limit none, state)
  | .check quick limit (some table) => match state.catalog.findTable table with
    | some (position, _) => .ok (checkQuery quick limit (some position), state)
    | none => match state.catalog.findView table with
      | some (position, _) => .ok (checkQuery quick limit (some position), state)
      | none => if reservedName table then .error { path := [], kind := .systemTable }
        else .ok (.prepareError (.noSuchTable table), state)
  | .foreignKeyCheck none => match (List.range state.catalog.length).filterMap state.catalog.keyMismatch with
    | [] => .ok (keyCheckQuery none, state)
    | [error] => .ok (.prepareError error, state)
    | _ :: _ :: _ => .error { path := [], kind := .foreignKeyMismatchOrder }
  | .foreignKeyCheck (some table) => match state.catalog.findTable table with
    | some (position, _) => match state.catalog.keyMismatch position with
      | some error => .ok (.prepareError error, state)
      | none => .ok (keyCheckQuery (some position), state)
    | none => match state.catalog.findView table with
      | some (position, _) => .ok (keyCheckQuery (some position), state)
      | none => if reservedName table then .error { path := [], kind := .systemTable }
        else .ok (.prepareError (.noSuchTable table), state)

/-! A stored view supplies its output columns to {lit}`PRAGMA table_info`. -/

/-- The row of {lit}`PRAGMA table_info` for column {lit}`cid` of a view: its name, its normalized
declared type or the empty text, then {lit}`notnull` 0, {lit}`dflt_value` NULL and {lit}`pk` 0. -/
def viewInfoRow (cid : Nat) (column : CatalogColumn) : List Value :=
  [.integer cid, .text column.name.bytes, pragmaText (column.declaredType.getD ""),
    .integer 0, .null, .integer 0]

/-- The pragma query of the columns of a view. -/
def viewInfoStatement (columns : List CatalogColumn) : Resolved.Statement :=
  .query (pragmaQuery (.fixed tableInfoNames.length
    (columns.zipIdx.map fun (column, cid) => viewInfoRow cid column)) tableInfoNames) []

/-- Resolve {lit}`PRAGMA table_info(view)` for a name that the catalog holds as a view: the
rows of {name}`viewInfoRow` for the columns that {name}`viewColumns` reads, as the resolver of
a SELECT expands the view now. SQLite reads the columns only to describe them, so a query
error that it finds only when a statement runs the view, and the width check of the view's own
explicit name list, are not errors of the pragma ({name}`viewPrepareFailure`). A missing table
or a cycle is the prepare error of the pragma. The state is unchanged. -/
def resolveViewTableInfo (context : ResolveContext) (state : ResolveState) (view : Identifier)
    (env : ReadEnvironment := {}) :
    Except NodeRestriction (Resolved.Statement × ResolveState) :=
  match viewColumns context state.catalog view env with
  | .ok columns => .ok (viewInfoStatement columns, state)
  | .error issue => (readIssueResolution state.catalog issue).map fun (statement, _) => (statement, state)

/-! {lit}`PRAGMA table_info` of a view (ADR 0019, D5). SQLite reads the view's current columns
the way a query reads them, so the pragma reuses the select resolver: the rows describe the
columns of {lit}`SELECT * FROM view`. A view that SQLite cannot read gives the prepare error of
that query. -/

/-- Resolve a pragma statement: {lit}`PRAGMA table_info` of a view is {name}`resolveViewTableInfo`,
and every other pragma is {name}`resolvePragma`. Supply the read environment
to resolve the sources of a view across schemas. -/
def resolveStatementPragma (context : ResolveContext) (state : ResolveState)
    (pragma : Syntax.Pragma) (env : ReadEnvironment := {}) :
    Except NodeRestriction (Resolved.Statement × ResolveState) :=
  match pragma with
  | .tableInfo table =>
    if (state.catalog.findView table).isSome then resolveViewTableInfo context state table env
    else resolvePragma state (.tableInfo table)
  | .setting setting value => resolvePragma state (.setting setting value)
  | .foreignKeyList table => resolvePragma state (.foreignKeyList table)
  | .check quick limit table => resolvePragma state (.check quick limit table)
  | .foreignKeyCheck table => resolvePragma state (.foreignKeyCheck table)

end Belay.Sqlite.Model
