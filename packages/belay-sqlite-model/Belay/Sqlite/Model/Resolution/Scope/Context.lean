module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
import Belay.Sqlite.Model.Resolution.Write.ConflictPolicy -- shake: keep (Verso reference to Catalog.writePolicy)

public section

set_option doc.verso true

/-! The result of name resolution. A resolved statement refers to catalog
positions instead of names, an INSERT row has one value for each table column, and
literal values are converted. A SQLite prepare error takes the place of the
statement that SQLite refuses to prepare. A model restriction refuses the whole
script: SQLite accepts that SQL, but the model does not describe it. -/

namespace Belay.Sqlite.Model

/-- A model restriction: SQLite accepts the SQL, but the model does not describe
it, so the whole script is refused before any proof. The statement index and the
path of the node in the {name}`Syntax.Statement` locate the SQL for diagnostics. -/
structure Restriction where
  /-- The zero-based statement index. -/
  statement : Nat
  /-- Child positions from the statement to the refused node; empty for the statement. -/
  path : List Nat
  /-- Which restriction of the registry refuses the SQL. -/
  kind : RestrictionKind
  deriving Repr, DecidableEq

/-- The message of a restriction that users read: the message of its kind. -/
def Restriction.reason (restriction : Restriction) : String := restriction.kind.message

/-- A model restriction inside one statement: the path of the refused node in the
{name}`Syntax.Statement` and the kind. It has no statement index, so the resolution of one
statement does not depend on where the statement is in the script; the resolution of the
script adds the index. For example,
{lean}`({ path := [1], kind := .rowidName } : NodeRestriction)` refuses child 1 of the statement. -/
structure NodeRestriction where
  /-- Child positions from the statement to the refused node; empty for the statement. -/
  path : List Nat
  /-- Which restriction of the registry refuses the SQL. -/
  kind : RestrictionKind
  deriving Repr, DecidableEq

/-- The message of a restriction inside a statement that users read: the message of its kind. -/
def NodeRestriction.reason (restriction : NodeRestriction) : String := restriction.kind.message

/-- The restriction inside a statement as a restriction of the script, at the zero-based
statement index. For example,
{assert}`(({ path := [1], kind := .rowidName } : NodeRestriction).at 2).statement = 2`. -/
def NodeRestriction.at (restriction : NodeRestriction) (statement : Nat) : Restriction :=
  { statement, path := restriction.path, kind := restriction.kind }

namespace Resolved

/-- Where one column of INSERT from a query takes its value (ADR 0019, D4): from the result column of
the query at the position, which the column's affinity then stores, or from a cell that resolution
fixed, as for an omitted column of INSERT with {lit}`VALUES`. -/
inductive SourceCell where
  /-- The result column of the query at the position. -/
  | source (column : Nat)
  /-- A cell that does not read the query: an omitted column's default or the clock. -/
  | cell (cell : Cell)
  deriving Repr, DecidableEq

/-- One statement after name resolution. For example, an INSERT into the table at
catalog position 0 with one full row is {lean}`Statement.insert 0 [[Cell.value Value.null]] []`.
A write names its table by catalog position; execution reads the table's columns, keys
and conflict algorithms from the catalog of the database it runs on. -/
inductive Statement where
  /-- Append the unresolved named view at the given catalog position, with empty storage. -/
  | createView (position : Nat) (name : Identifier) (view : CatalogView)
  /-- Create the named table at the catalog position, which is the end of the catalog. -/
  | createTable (position : Nat) (name : Identifier) (table : CatalogTable)
  /-- Create the named index at the catalog position, which is the end of the catalog. -/
  | createIndex (position : Nat) (name : Identifier) (index : CatalogIndex)
  /-- Create the named trigger at the catalog position, which is the end of the catalog
  (ADR 0018, D5). -/
  | createTrigger (position : Nat) (name : Identifier) (trigger : CatalogTrigger)
  /-- Append the column to the table at the catalog position. With {lit}`refusesPopulated`,
  which resolution sets when foreign keys are on and the column has a {lit}`REFERENCES`
  constraint whose written default is not a literal NULL, a table with rows is refused with
  {lit}`ExecutionError.referenceColumnDefault` (SQLite's {lit}`sqlite3AlterFinishAddColumn`). -/
  | addColumn (table : Nat) (column : CatalogColumn) (refusesPopulated : Bool := false)
  /-- Remove the catalog objects at the positions, with their rows ({lit}`Catalog.drop`):
  DROP TABLE removes its table and the indexes on it, DROP INDEX one index, and a DROP
  with {lit}`IF EXISTS` of a missing object none. With {lit}`rules`, DROP TABLE of a table
  that foreign keys reference first deletes its rows with their foreign-key actions, as SQLite
  does (ADR 0018, D4), and the triggers that the actions fire run (D5). -/
  | drop (positions : List Nat) (rules : Option WriteRules := none)
  /-- ALTER TABLE RENAME TO and RENAME COLUMN (ADR 0019, D4): replace the catalog by the catalog that
  resolution computed ({lit}`renameCatalog`). It has the objects of the catalog at the same positions, with
  the new name and the rewritten definitions, so every table keeps its rows, rowids and position. -/
  | rewrite (catalog : Catalog)
  /-- ALTER TABLE DROP COLUMN (ADR 0019, D4): remove the column at the index from the table at the catalog
  position and the cell of the column from each of its rows, and store the catalog that resolution computed
  ({lit}`resolveDropColumn`): the catalog without the column ({lit}`Catalog.dropColumn`), with the views and the
  triggers as SQLite rewrites them. Every other table keeps its rows, and the table keeps its position, its
  rowids and the order of its rows. -/
  | dropColumn (table index : Nat) (catalog : Catalog)
  /-- Start a transaction. -/
  | begin
  /-- Commit the transaction. -/
  | commit
  /-- Roll the transaction back. -/
  | rollback
  /-- Insert full rows, with one cell for each column in table order ({name}`Cell`), and
  keep every unique key of the table ({name}`Catalog.uniqueKeys`) unique. The
  {lit}`RETURNING` columns are an expression over the written row and its name each,
  none without {lit}`RETURNING`; the execution semantics does not read them. The
  subqueries are those that the cells name by index (ADR 0018, D1), as for a query. With
  foreign keys on and a key that the write must check, or with a trigger that it may fire,
  {lit}`rules` are what it runs row by row ({name}`WriteRules`); they are none without either
  (ADR 0018, D4 and D5). -/
  | insert (table : Nat) (rows : List (List Cell)) (returning : List (Expr × String))
      (subqueries : List Query := []) (rules : Option WriteRules := none)
  /-- In every row where the optional filter condition is true (every row without a
  filter), set each column position to its expression, evaluated on the old row and
  stored with the column's affinity. A literal update of slice 3a is the special case
  of {lit}`.literal` values and the filter {lit}`column = integer`. The unique keys and
  the {lit}`RETURNING` columns, the subqueries and {lit}`rules` are as for INSERT. -/
  | update (table : Nat) (assignments : List (Nat × Expr)) (filter : Option Expr)
      (returning : List (Expr × String)) (subqueries : List Query := []) (rules : Option WriteRules := none)
  /-- INSERT with {lit}`ON CONFLICT` clauses or a conflict algorithm other than ABORT: the
  rows as for {name}`Statement.insert`, the clauses in written order, and the statement's
  {lit}`OR` algorithm, if any. The algorithm of each constraint is
  {name}`Catalog.writePolicy` of that algorithm. Each row is handled by the first clause
  whose target key has a conflicting row, or else by the algorithms of the constraints
  that it fails. The subqueries and {lit}`rules` are as for INSERT. -/
  | upsert (table : Nat) (rows : List (List Cell)) (clauses : List ConflictClause)
      (returning : List (Expr × String)) (algorithm : Option ConflictAlgorithm)
      (subqueries : List Query := []) (rules : Option WriteRules := none)
  /-- INSERT from a query (ADR 0019, D4): each row of the query's source production fills the
  columns by {name}`SourceCell` in table order, and then is written as {name}`Statement.upsert` writes
  its rows, with the same {lit}`ON CONFLICT` clauses, algorithm, {lit}`RETURNING` columns and rules. The
  query and its subqueries are those of a query statement. The source rows come from the database
  at the start of the statement, in the orders that SQLite may read them. -/
  | insertSelect (table : Nat) (cells : List SourceCell) (query : Query) (clauses : List ConflictClause)
      (returning : List (Expr × String)) (algorithm : Option ConflictAlgorithm)
      (subqueries : List Query := []) (rules : Option WriteRules := none)
  /-- Remove every row where the optional filter condition is true (every row without a
  filter). The {lit}`RETURNING` columns are evaluated on each removed row; the
  execution semantics does not read them. The subqueries and {lit}`rules` are as for
  INSERT. -/
  | delete (table : Nat) (filter : Option Expr) (returning : List (Expr × String))
      (subqueries : List Query := []) (rules : Option WriteRules := none)
  /-- SQLite refuses to prepare the statement with this error. -/
  | prepareError (error : PrepareError)
  /-- Run a query: it reads the database, changes nothing, and has result rows. The
  subqueries are those that its expressions name by index (ADR 0018, D1); a subquery's
  expressions name only subqueries after it in the list. -/
  | query (query : Query) (subqueries : List Query)
  /-- {lit}`PRAGMA setting = value`, with the value of the setting after it. For
  {lit}`foreign_keys`, the value is the new value outside a transaction, and the value before
  it inside one, where SQLite ignores the pragma (ADR 0018, D4); {lit}`recursive_triggers`
  takes the new value also inside a transaction (ADR 0019, D2). It changes no table, gives no
  row and never fails; resolution follows the setting. -/
  | setting (setting : Syntax.PragmaSetting) (on : Bool)
  deriving Repr, DecidableEq

/-! The catalog that a resolved statement leaves when it succeeds. Resolution and
execution change the catalog with the same functions ({lit}`Catalog.createTableWithSequence`,
{lit}`Catalog.createIndex`, {lit}`Catalog.addColumn`, {lit}`Catalog.drop`), and this function names that
change once, so the theorems that relate them can state it. -/

/-- The catalog after the statement succeeds on the given catalog: CREATE TABLE, CREATE
INDEX, CREATE VIEW, CREATE TRIGGER, ADD COLUMN and DROP apply their catalog function, a rewrite (rename) and a DROP COLUMN return the catalog that they carry, and every other statement leaves the catalog unchanged. Transaction control is not a
catalog change here; {lit}`ResolveState.after` handles it. For example,
{lean}`(Statement.begin.applyCatalog [] : Catalog)` is the empty catalog. -/
def Statement.applyCatalog : Statement → Catalog → Catalog
  | .createView _ name view, catalog => catalog.createView name view
  | .createTable _ name table, catalog => catalog.createTableWithSequence name table
  | .createIndex _ name index, catalog => catalog.createIndex name index
  | .createTrigger _ name trigger, catalog => catalog.createTrigger name trigger
  | .addColumn position column _, catalog => catalog.addColumn position column
  | .drop positions _, catalog => catalog.drop positions
  | .rewrite renamed, _ => renamed
  | .dropColumn _ _ stored, _ => stored
  | .begin, catalog | .commit, catalog | .rollback, catalog | .insert .., catalog | .update .., catalog
  | .upsert .., catalog | .insertSelect .., catalog | .delete .., catalog | .prepareError _, catalog | .query .., catalog
  | .setting .., catalog => catalog

/-- The form of a resolved statement, for the rules that only classify statements (ADR
0013, D7). -/
inductive Statement.Kind where
  /-- CREATE TABLE or ADD COLUMN: a definition that changes a table. -/
  | definition
  /-- CREATE VIEW: append an unresolved catalog definition without stored rows. -/
  | view
  /-- CREATE INDEX. -/
  | index
  /-- CREATE TRIGGER (ADR 0018, D5). -/
  | trigger
  /-- DROP TABLE, VIEW, INDEX or TRIGGER: a removal from the catalog. -/
  | drop
  /-- ALTER TABLE RENAME TO, RENAME COLUMN or DROP COLUMN: the catalog definitions change, and the rows stay or lose
  the cell of the dropped column. -/
  | rewrite
  /-- BEGIN, COMMIT or ROLLBACK: transaction control. -/
  | control
  /-- INSERT, INSERT with {lit}`ON CONFLICT` or a conflict algorithm, UPDATE or DELETE. -/
  | write
  /-- A query. -/
  | query
  /-- A statement that SQLite refuses to prepare. -/
  | prepareError
  /-- {lit}`PRAGMA setting = value`: it changes the setting that resolution follows. -/
  | setting
  deriving Repr, DecidableEq

/-- The form of the statement ({name}`Statement.Kind`). Every rule that only asks which form
a statement has reads it, so a new statement form gets a form here first. -/
@[simp] def Statement.kind : Statement → Statement.Kind
  | .createTable .. | .addColumn .. => .definition
  | .createView .. => .view
  | .createIndex .. => .index
  | .createTrigger .. => .trigger
  | .drop .. => .drop
  | .rewrite _ | .dropColumn .. => .rewrite
  | .begin | .commit | .rollback => .control
  | .insert .. | .upsert .. | .insertSelect .. | .update .. | .delete .. => .write
  | .query .. => .query
  | .prepareError _ => .prepareError
  | .setting .. => .setting

/-- Whether the statement is transaction control ({name}`Statement.Kind.control`), BEGIN,
COMMIT or ROLLBACK, or a setting ({name}`Statement.Kind.setting`). These change the saved
catalog of a transaction or a setting of the connection instead of the catalog; every other
statement is not control. -/
def Statement.isControl (statement : Statement) : Bool :=
  match statement.kind with
  | .control | .setting => true
  | .definition | .view | .index | .trigger | .drop | .rewrite | .write | .query | .prepareError => false

end Resolved

/-- The result of resolving a script: the resolved statements and the catalog after
all of them succeed, or a model restriction. -/
inductive ResolveResult where
  /-- Every statement resolved; a statement that SQLite refuses is a prepare error. -/
  | resolved (statements : List Resolved.Statement) (catalog : Catalog)
  /-- The model does not describe the script. -/
  | restricted (restriction : Restriction)
  deriving Repr, DecidableEq

/-! Statement preparation uses the current mode to check defaults and constraints. -/

/-- Whether the statements only describe a catalog, or are statements that the
execution semantics runs. A description, such as the schema text that SQLite keeps,
may contain the engine's statistics tables, which a statement that runs may not create.
Both modes admit constraints, defaults and indexes (ADR 0014). -/
inductive Mode where
  /-- The statements describe a catalog; nothing runs them. -/
  | description
  /-- The execution semantics runs the statements. -/
  | execution
  deriving Repr, DecidableEq

/-- The inputs of resolution besides the catalog. -/
structure ResolveContext where
  /-- The execution profile, which supplies the limits. -/
  profile : Profile
  /-- Whether the statements describe a catalog or are run. -/
  mode : Mode

/-- The resolution of one statement: the resolved statement and the catalog after
it succeeds, or a model restriction inside the statement. -/
abbrev StatementResolution := Except NodeRestriction (Resolved.Statement × Catalog)

/-- SQLite's constant-default preparation check for the forms classified here:
literals, time keywords, parameters, signs, equality and qualified column references.
Unquoted TRUE and FALSE are constant keywords; other nested identifiers are
column references. SQLite refuses qualified column references as nonconstant
defaults, and a parameter as not constant. This is a SQLite rule. For example,
{lean}`constantDefaultExpression (.compare .eq (.numeric "1") (.numeric "1"))` is true.
For the other expression forms, return true to leave their existing model
restriction in control; true does not establish that SQLite accepts those forms.
These checks describe SQLite preparation errors. Supported-domain admission and
default evaluation are separate. -/
def constantDefaultExpression : Syntax.Expr → Bool
  | .null | .numeric _ | .string _ | .blob _ | .currentTime _ => true
  | .parameter _ => false
  | .identifier name quote => quote == .none && booleanKeywordName name
  | .negate operand | .positive operand | .collate operand _ => constantDefaultExpression operand
  | .qualified .. => false
  | .compare .eq left right => constantDefaultExpression left && constantDefaultExpression right
  | .compare .ne .. | .compare .lt .. | .compare .le .. | .compare .gt .. | .compare .ge ..
  | .compare .is .. | .compare .isNot .. => true
  | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. => true
  | .arithmetic .. | .cast .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. => true

/-- SQLite's constant-default preparation check for a written DEFAULT, with the
classification scope of {name}`constantDefaultExpression`. A bare identifier is permitted:
TRUE and FALSE are boolean keywords, and other names are stored as text. Other
expressions use {name}`constantDefaultExpression`, including its permissive
classification of forms that remain model restrictions. For example,
{lean}`constantDefault (.identifier (name! "hello") .none)` is true. Omit the DEFAULT
constraint when a column needs no default. -/
def constantDefault (expression : Syntax.Expr) : Bool :=
  match expression with
  | .identifier .. => true
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call ..
  | .arithmetic .. | .cast .. | .qualified .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. =>
    constantDefaultExpression expression

/-- Whether the constraint is PRIMARY KEY. -/
def Syntax.ColumnConstraint.isPrimaryKey : Syntax.ColumnConstraint → Bool
  | .primaryKey .. => true
  | .notNull _ | .unique _ | .default _ _ | .collate _ | .check .. | .references .. | .generated .. | .deferral _ => false

/-- The error that SQLite reports while it parses a constraint of the column, or none: a
{lit}`COLLATE` that names no collation ({name}`Collation.named?`) is
{lit}`no such collation sequence`, and a {lit}`REFERENCES` with more than one column is
{name}`ExprError.foreignKeyOneColumn`. -/
def Syntax.ColumnConstraint.parseError (column : Identifier) : Syntax.ColumnConstraint → Option ExprError
  | .collate name => if (Collation.named? name).isSome then none else some (.noSuchCollation name)
  | .references table columns _ _ =>
    if columns.length > 1 then some (.foreignKeyOneColumn column table) else none
  | .notNull _ | .primaryKey .. | .unique _ | .default _ _ | .check .. | .generated .. | .deferral _ => none

/-- Whether the constraint is UNIQUE. -/
def Syntax.ColumnConstraint.isUnique : Syntax.ColumnConstraint → Bool
  | .unique _ => true
  | .notNull _ | .primaryKey .. | .default _ _ | .collate _ | .check .. | .references .. | .generated .. | .deferral _ => false

/-- Whether the constraint is a DEFAULT that SQLite refuses as not constant. -/
def Syntax.ColumnConstraint.nonconstantDefault : Syntax.ColumnConstraint → Bool
  | .default value _ => !constantDefault value
  | .notNull _ | .primaryKey .. | .unique _ | .collate _ | .check .. | .references .. | .generated .. | .deferral _ => false

/-- A prepare error leaves the catalog unchanged. -/
def prepareError (catalog : Catalog) (error : PrepareError) : StatementResolution :=
  .ok (.prepareError error, catalog)

/-- A model restriction at a path of the statement. -/
def restrict (path : List Nat) (kind : RestrictionKind) : StatementResolution :=
  .error { path := path, kind := kind }

/-- Turn a value issue into the statement's resolution: a prepare error keeps the
catalog, a restriction refuses the script. -/
def issueResolution (catalog : Catalog) (path : List Nat) : ValueIssue → StatementResolution
  | .prepare error => prepareError catalog (.expression error)
  | .restriction inner reason => restrict (path ++ inner) reason

/-! Classify read-only statements before resolution. -/

/-- Whether the statement only reads: a {lit}`SELECT`, or a pragma that only reads
({name}`Syntax.Pragma.readsOnly`). -/
def Syntax.Statement.readsOnly : Syntax.Statement → Bool
  | .select .. => true
  | .pragma form => form.readsOnly
  | .createTable .. | .createView .. | .createIndex .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView ..
  | .dropIndex .. | .begin _ | .commit | .rollback | .insert .. | .insertSelect .. | .update .. | .delete ..
  | .createTrigger .. | .dropTrigger .. => false

/-! Column names of the result set produced by a resolved statement. -/

/-- The names of the result columns of the statement: those of a query, and those of the
{lit}`RETURNING` clause of a write; none for another statement. -/
def Resolved.Statement.resultNames : Resolved.Statement → List String
  | .query resolved _ => resolved.names
  | .insert _ _ returning .. | .update _ _ _ returning .. | .upsert _ _ _ returning .. | .insertSelect _ _ _ _ returning .. | .delete _ _ returning .. =>
    returning.map (·.2)
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. | .begin | .commit | .rollback
  | .prepareError _ | .setting .. => []

/-! Identify transaction control in SQL syntax before resolution. -/

/-- Whether a statement is BEGIN, COMMIT or ROLLBACK. -/
def Syntax.Statement.transactionControl : Syntax.Statement → Bool
  | .begin _ | .commit | .rollback => true
  | .createTable .. | .createView .. | .createIndex .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView .. | .dropIndex .. | .createTrigger ..
  | .dropTrigger .. | .insert .. | .insertSelect .. | .update .. | .delete .. | .select .. | .pragma _ => false

/-! The resolver tracks schema changes and settings across the statements in a transaction. -/

/-- The catalog during resolution, the catalog that the open transaction saved, and whether
foreign keys and recursive triggers are on. Omit {lit}`saved` outside a transaction, and
{lit}`foreignKeys` and {lit}`recursiveTriggers` for a setting that is off. -/
structure ResolveState where
  /-- The current catalog. -/
  catalog : Catalog
  /-- The catalog at BEGIN, while a transaction is open. -/
  saved : Option Catalog := none
  /-- Whether foreign keys are on ({lit}`PRAGMA foreign_keys`). -/
  foreignKeys : Bool := false
  /-- Whether a trigger fires again while it runs, and the rows that REPLACE deletes fire the
  DELETE triggers ({lit}`PRAGMA recursive_triggers`). -/
  recursiveTriggers : Bool := false
  deriving Repr, DecidableEq

/-- The state with the setting at the value. -/
def ResolveState.set (state : ResolveState) (on : Bool) : Syntax.PragmaSetting → ResolveState
  | .foreignKeys => { state with foreignKeys := on }
  | .recursiveTriggers => { state with recursiveTriggers := on }

/-- The state at the start of a script, outside a transaction: the catalog, with the settings
of the profile. -/
def ResolveState.initial (profile : Profile) (catalog : Catalog) : ResolveState :=
  { catalog, foreignKeys := profile.foreignKeys, recursiveTriggers := profile.recursiveTriggers }

/-- The value of a setting in the state. -/
def ResolveState.setting (state : ResolveState) : Syntax.PragmaSetting → Bool
  | .foreignKeys => state.foreignKeys
  | .recursiveTriggers => state.recursiveTriggers

/-- The state after a statement that is not transaction control: the catalog after
the statement, and the same saved catalog and setting. -/
def ResolveState.withCatalog (state : ResolveState) (result : StatementResolution) :
    Except NodeRestriction (Resolved.Statement × ResolveState) :=
  result.map fun (statement, catalog) => (statement, { state with catalog := catalog })

/-! Resolve a list in order and stop at the first issue, with and without the name trace. The traced
forms keep the occurrences of every item that ran, including the failing one. -/

/-- Resolve the items in order from a starting position, and stop at the first issue. -/
def resolveAllFrom (resolveOne : Nat → α → Except ε β) (start : Nat) :
    List α → Except ε (List β)
  | [] => .ok []
  | item :: rest => do
    let value ← resolveOne start item
    let values ← resolveAllFrom resolveOne (start + 1) rest
    return value :: values

/-- Resolve a list in order from position zero, and stop at the first issue. -/
def resolveAll (resolveOne : Nat → α → Except ε β) (items : List α) : Except ε (List β) :=
  resolveAllFrom resolveOne 0 items

/-- The traced form of {name}`resolveAllFrom`: resolve the items in order from a starting position,
and stop at the first issue; the trace holds the occurrences of the items up to the failing one. -/
def resolveAllFromTraced (resolveOne : Nat → α → Traced ε β) (start : Nat) :
    List α → Traced ε (List β)
  | [] => pure []
  | item :: rest => do
    let value ← resolveOne start item
    let values ← resolveAllFromTraced resolveOne (start + 1) rest
    return value :: values

/-- The traced form of {name}`resolveAll`: resolve a list in order from position zero. -/
def resolveAllTraced (resolveOne : Nat → α → Traced ε β) (items : List α) : Traced ε (List β) :=
  resolveAllFromTraced resolveOne 0 items

end Belay.Sqlite.Model
