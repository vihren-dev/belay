module

public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The conflict algorithms of SQLite (ADR 0012, amendment 4, slice 5d): what a statement
does when a row fails a unique key or NOT NULL. The {lit}`OR` clause of INSERT and the
{lit}`ON CONFLICT` clause of a constraint name one of them. -/

namespace Belay.Sqlite.Model

/-- A conflict algorithm. ABORT is the default of every constraint and statement. -/
inductive ConflictAlgorithm where
  /-- {lit}`ROLLBACK`: fail the statement and roll back the open transaction. -/
  | rollback
  /-- {lit}`ABORT`: fail the statement and undo its changes. -/
  | abort
  /-- {lit}`FAIL`: fail the statement and keep the changes of its earlier rows. -/
  | fail
  /-- {lit}`IGNORE`: skip the row. -/
  | ignore
  /-- {lit}`REPLACE`: delete the conflicting rows, or use the default for a NULL. -/
  | replace
  deriving Repr, DecidableEq

/-! The {lit}`PRAGMA` statements as written (ADR 0018, D4; ADR 0019, D2): the setting pragmas,
the pragmas that report facts of the schema, and the checks of the constraints. The frontend refuses every other pragma and a
schema name such as {lit}`main.`. -/

namespace Syntax

/-- A pragma that sets or reads one setting of the connection. -/
inductive PragmaSetting where
  /-- {lit}`foreign_keys` (ADR 0018, D4). -/
  | foreignKeys
  /-- {lit}`recursive_triggers` (ADR 0019, D2). -/
  | recursiveTriggers
  deriving Repr, BEq, DecidableEq

/-- The name of the setting as SQLite gives it to the column of its query, for example
{lit}`foreign_keys`. -/
def PragmaSetting.sqlName : PragmaSetting → String
  | .foreignKeys => "foreign_keys"
  | .recursiveTriggers => "recursive_triggers"

/-- A {lit}`PRAGMA` statement of the model. The names of the tables are as written; the
frontend removes their quotes. -/
inductive Pragma where
  /-- {lit}`PRAGMA setting = value` or {lit}`PRAGMA setting(value)`, with the value as
  {lit}`sqlite3GetBoolean` reads it, or the query {lit}`PRAGMA setting` with
  {lean}`(none : Option Bool)`. -/
  | setting (setting : PragmaSetting) (value : Option Bool)
  /-- {lit}`PRAGMA table_info(table)`: one row for each column of the table that is not
  generated. -/
  | tableInfo (table : Identifier)
  /-- {lit}`PRAGMA foreign_key_list(table)`: one row for each column of each foreign key of the
  table. -/
  | foreignKeyList (table : Identifier)
  /-- {lit}`PRAGMA integrity_check` or, with {lit}`quick`, {lit}`PRAGMA quick_check`: the row
  {lit}`ok`, or one row for each failure of a constraint, at most {lit}`limit` rows, 100 for a
  {lit}`limit` of 0, for every table or the named one. -/
  | check (quick : Bool) (limit : Nat) (table : Option Identifier)
  /-- {lit}`PRAGMA foreign_key_check`, alone or with a table name: one row for each child row
  whose foreign key finds no parent row, for every table or the named one. -/
  | foreignKeyCheck (table : Option Identifier)
  deriving Repr, BEq, DecidableEq

/-- The name of the column of a check pragma, which is also the name of the pragma:
{lit}`quick_check` with {lit}`quick`, else {lit}`integrity_check`. -/
def checkName (quick : Bool) : String := if quick then "quick_check" else "integrity_check"

/-- Whether the pragma only reads: every form except a setting with a value. For example,
{lean}`(Pragma.setting .foreignKeys (some true)).readsOnly = false`. -/
def Pragma.readsOnly : Pragma → Bool
  | .setting _ value => value.isNone
  | .tableInfo _ | .foreignKeyList _ | .check .. | .foreignKeyCheck _ => true

/-! The places of the name tokens in the source text of a result column. SQLite keeps the text
of an unaliased expression as the name of a view column, and a rename of a table or column
rewrites the name tokens of that text. The frontend therefore records, for each name token of the
text, where it stands in the text, how it was quoted, and the node paths of the name in the
statement, among which is the path that the name trace reports for the same name. The frontend
records them in the body of a stored view, whose column names are such texts; the text of a result
column elsewhere has no tokens. The trace and the resolved forms do not read the tokens. -/


/-- How an identifier was written: unquoted, or in double quotes, brackets or backticks.
SQLite reads an unquoted {lit}`TRUE` or {lit}`FALSE` as a keyword, and a double-quoted
name as a string when no column has it; brackets and backticks only quote. -/
inductive QuoteKind where
  /-- An unquoted identifier, such as {lit}`a`. -/
  | none
  /-- An identifier in double quotes, such as {lit}`"a"`. -/
  | double
  /-- An identifier in brackets, such as {lit}`[a]`. -/
  | bracket
  /-- An identifier in backticks, such as {lit}`` `a` ``. -/
  | backtick
  /-- A string in single quotes where the grammar expects a name, such as {lit}`t.'a'`. An
  expression never holds an identifier of this kind: a string there is a literal. -/
  | single
  deriving Repr, DecidableEq

/-- The name as it stands in a text with the quote: the quote characters around it, and a quote
character in the name doubled. For example, {lean}`Identifier.ofString "a\"b"` in double quotes is
{lit}`"a""b"`. -/
def QuoteKind.render (quote : QuoteKind) (name : String) : String :=
  match quote with
  | .none => name
  | .double => "\"" ++ name.replace "\"" "\"\"" ++ "\""
  | .bracket => "[" ++ name ++ "]"
  | .backtick => "`" ++ name.replace "`" "``" ++ "`"
  | .single => "'" ++ name.replace "'" "''" ++ "'"

/-- One name token of a source text. Its {lit}`start` and {lit}`stop` are byte offsets in the
text, so the text between them is the name as written, with its quotes. Its {lit}`paths` are the
node paths of the name in the expression of the result column ({lit}`NameOccurrence.path` of the
name trace, without the steps up to the expression), or, when {lit}`subquery` is the index of an
indexed subquery inside the text, in that subquery. The frontend records every token that is a
single name, including the names that are no column or table, such as aliases; a client
chooses the token that has the path of an occurrence. -/
structure NameToken where
  /-- The index of the indexed subquery that holds the name, or none for a name of the expression
  itself. -/
  subquery : Option Nat := none
  /-- The node paths of the name, from the expression or from the subquery. The range of a
  token can be the range of several nodes, such as an identifier and its name part, and the name
  trace uses the path of the node that it visits, so a token lists the path of every node with
  its range. -/
  paths : List (List Nat)
  /-- The first byte of the token in the text. -/
  start : Nat
  /-- The byte after the token in the text. -/
  stop : Nat
  /-- How the token was quoted. -/
  quote : QuoteKind
  deriving Repr, DecidableEq

/-- A source text as written, with the places of its name tokens. A text without recorded tokens
is a plain string, which the coercion from {name}`String` turns into a text without tokens. -/
structure SourceText where
  /-- The text, as it is the name of a view column. It is empty for a CHECK constraint whose label is the name of
  the constraint. -/
  text : String := ""
  /-- The name tokens of the text, in text order. -/
  tokens : List NameToken := []
  deriving Repr, DecidableEq

/-- A plain string is a text without recorded tokens. -/
instance : Coe String SourceText := ⟨fun text => { text }⟩

/-! Expressions and clauses as written, before name resolution; {lit}`Syntax` adds the
statements. Names are the decoded identifier text, with their case kept; omitted parts are
{lit}`none`. The frontend maps each parser production to one constructor without reading the
schema, and refuses syntax that has no constructor. Numeric literals keep their token text. -/


/-- The schema name that reads the fixed initial database of a two-state query: in
{lit}`before.t` the table {lit}`t` is the one of the initial database, as in an observation of
the database before a program ran. MAIN and TEMP name current schemas instead. -/
def initialSchemaName : Identifier := name! "before"

/-- Whether a written schema name is {name}`initialSchemaName`, compared without ASCII letter
case. For example, {lean}`Identifier.isInitialSchema (name! "BEFORE")` is {lean}`true`. -/
def _root_.Belay.Sqlite.Model.Identifier.isInitialSchema (name : Identifier) : Bool := name.sameName initialSchemaName

/-- What {lit}`RAISE` does in a trigger (ADR 0018, D5): {lit}`IGNORE` ends the row, and the
others fail the statement with that conflict algorithm. -/
inductive RaiseKind where
  /-- {lit}`RAISE(IGNORE)`. -/
  | ignore
  /-- {lit}`RAISE(ROLLBACK, message)`. -/
  | rollback
  /-- {lit}`RAISE(ABORT, message)`. -/
  | abort
  /-- {lit}`RAISE(FAIL, message)`. -/
  | fail
  deriving Repr, DecidableEq

/-- An expression as written. For example, the literal {lit}`-5` is
{lean}`Expr.negate (.numeric "5")`. -/
inductive Expr where
  /-- The {lit}`NULL` keyword. -/
  | null
  /-- A numeric literal's token text, for example {lean}`Expr.numeric "1_000"`. -/
  | numeric (text : String)
  /-- A string literal's decoded UTF-8 bytes, without the quotes. -/
  | string (bytes : List UInt8)
  /-- A blob literal's decoded bytes, for example {lit}`X'00FF'` gives two bytes. -/
  | blob (bytes : List UInt8)
  /-- A parameter ({lit}`?`, {lit}`?2`, {lit}`:name`) with its number in its statement (ADR 0019,
  D1): the statement reads item {lit}`number` of its bound values, from 1, when it runs. -/
  | parameter (number : Nat)
  /-- The keywords {lit}`CURRENT_TIME`, {lit}`CURRENT_DATE` or
  {lit}`CURRENT_TIMESTAMP`, as written. -/
  | currentTime (keyword : String)
  /-- An identifier with how it was quoted ({name}`QuoteKind`), which decides SQLite's
  double-quoted-string fallback and whether {lit}`TRUE` and {lit}`FALSE` are keywords. -/
  | identifier (name : Identifier) (quote : QuoteKind)
  /-- A qualified column name {lit}`source.column`, with both names as written. The
  source is a table name or an alias. With a {lit}`schema`, as in {lit}`before.t.c`, it names
  a column of the table {lit}`t` of that schema only; an alias hides the table name, as in
  SQLite. Use {lean}`(none : Option Identifier)` for the two-part form. -/
  | qualified (source column : Identifier) (schema : Option Identifier := none)
  /-- Unary minus. -/
  | negate (operand : Expr)
  /-- Unary plus, which SQLite keeps as a no-op. -/
  | positive (operand : Expr)
  /-- A comparison: {lit}`=` or {lit}`==`, {lit}`<>`, {lit}`<`, {lit}`<=`, {lit}`>`,
  {lit}`>=`, {lit}`IS` or {lit}`IS NOT`. -/
  | compare (operator : Comparison) (left right : Expr)
  /-- {lit}`AND`. -/
  | and (left right : Expr)
  /-- {lit}`OR`. -/
  | or (left right : Expr)
  /-- {lit}`NOT`. -/
  | not (operand : Expr)
  /-- {lit}`IS NULL`, or {lit}`IS NOT NULL` (also {lit}`NOTNULL`) when {lit}`negated`. -/
  | isNull (operand : Expr) (negated : Bool)
  /-- A function call with {lit}`*` as its argument, such as {lit}`COUNT(*)`, with the
  function name as written. -/
  | callStar (name : String)
  /-- A function call with its arguments in written order, with the function name as
  written; {lit}`date()` has no arguments. The operators {lit}`->` and {lit}`->>` are calls
  of functions with those names, as SQLite's parser makes them. Resolution folds the name
  and decides the function. For example, {lit}`COALESCE(a, b)` is
  {lean}`Expr.call "COALESCE" [.identifier (name! "a") .none, .identifier (name! "b") .none]`. -/
  | call (name : String) (arguments : List Expr)
  /-- An arithmetic operator, {lit}`+`, {lit}`-`, {lit}`*`, {lit}`/` or {lit}`%`, between
  two expressions. -/
  | arithmetic (operator : ArithmeticOperator) (left right : Expr)
  /-- {lit}`CAST(operand AS typeName)`, with the type name as written. -/
  | cast (operand : Expr) (typeName : String)
  /-- {lit}`operand COLLATE name` (ADR 0014, slice 3): the operand's value with the named
  collation, as written. -/
  | collate (operand : Expr) (name : Identifier)
  /-- {lit}`EXISTS (q)` (ADR 0018, D1), where {lit}`q` is subquery {lit}`index` of the
  statement ({lit}`Subquery`); {lit}`NOT EXISTS` is {lit}`NOT` of it, as SQLite parses it. -/
  | exists (index : Nat)
  /-- {lit}`operand IN (q)`, or {lit}`operand NOT IN (q)` when {lit}`negated`, where {lit}`q` is
  subquery {lit}`index` of the statement. -/
  | inQuery (operand : Expr) (index : Nat) (negated : Bool)
  /-- A scalar subquery {lit}`(q)`, where {lit}`q` is subquery {lit}`index` of the statement. -/
  | subquery (index : Nat)
  /-- {lit}`operand IN (values)`, or {lit}`operand NOT IN (values)` when {lit}`negated`, with the
  values in written order; empty for {lit}`IN ()` (ADR 0018, D2). -/
  | inList (operand : Expr) (values : List Expr) (negated : Bool)
  /-- {lit}`operand BETWEEN low AND high`, or {lit}`NOT BETWEEN` when {lit}`negated`. -/
  | between (operand low high : Expr) (negated : Bool)
  /-- {lit}`CASE [base] WHEN ... THEN ... [ELSE ...] END`: the operands in written order, the
  base expression first when {lit}`hasBase`, then the {lit}`WHEN` and {lit}`THEN` expressions in
  pairs, then the {lit}`ELSE` expression, if any, as SQLite's parser holds them. -/
  | caseOf (operands : List Expr) (hasBase : Bool)
  /-- {lit}`left || right`. -/
  | concatenate (left right : Expr)
  /-- {lit}`RAISE(kind[, message])`, with the message for every kind but {lit}`IGNORE`; it is
  valid only in a trigger's statements (ADR 0018, D5). -/
  | raise (kind : RaiseKind) (message : Option Expr)
  deriving Repr, BEq, Inhabited

/-- One result column of a {lit}`SELECT`: {lit}`*`, or an expression with an
optional {lit}`AS` alias and its source text as written, which SQLite uses as the
column name when there is no alias. -/
inductive ResultColumn where
  /-- {lit}`*`: every column of every source. -/
  | star
  /-- {lit}`source.*`: every column of the source with this name, as written. -/
  | sourceStar (source : Identifier)
  /-- An expression, its alias, and its source text. -/
  | expression (value : Expr) (alias : Option Identifier) (text : SourceText)
  deriving Repr, BEq

/-- A table in {lit}`FROM`, or a table-valued function such as {lit}`json_each(json)`: its
name and its optional alias, both as written, and the arguments of a function; or an
indexed query with its optional alias. Use
{lean}`(none : Option Identifier)` for no alias, and {lean}`(none : Option (List Expr))` for a
table. -/
structure TableReference where
  /-- The table or function name; ignored when {lit}`query` names a derived source. -/
  table : Identifier
  /-- The alias of {lit}`table AS alias` or {lit}`table alias`. -/
  alias : Option Identifier
  /-- The arguments of a table-valued function in written order; none for a table or SELECT. -/
  arguments : Option (List Expr) := none
  /-- The indexed SELECT supplying this source. Use none for a named table or function;
  a derived source has no function arguments and uses its optional alias for qualification. -/
  query : Option Nat := none
  /-- The schema name of {lit}`schema.table`, as written. Omit it for an unqualified
  table. MAIN and TEMP select current tables in a schema family.
  {name}`initialSchemaName` selects an initial table in a two-state query. -/
  schema : Option Identifier := none
  deriving Repr, BEq

/-- Whether the reference names a table or view of the initial database, as in
{lit}`before.t` ({name}`initialSchemaName`). -/
def TableReference.readsInitial (reference : TableReference) : Bool := reference.schema.any (·.isInitialSchema)

/-- One join of {lit}`FROM` after the first table: the keywords of its operator, the
joined table, its optional {lit}`ON` condition and its optional {lit}`USING` column
names. For {lit}`, t` the operator has no keywords and all optional parts are absent. -/
structure Join where
  /-- The keywords of the join operator before {lit}`JOIN`, as written, such as
  {lean}`["LEFT", "outer"]`; empty for {lit}`,` and a plain {lit}`JOIN`. Lean reads the
  kind of the join from them, so the frontend does not fold their case. -/
  operator : List String
  /-- The joined table. -/
  source : TableReference
  /-- The {lit}`ON` condition. -/
  condition : Option Expr
  /-- The {lit}`USING` column names, as written. -/
  usingColumns : Option (List Identifier)
  deriving Repr, BEq

/-- One {lit}`ORDER BY` term: an expression, and whether it is {lit}`DESC`. -/
structure OrderTerm where
  /-- The term as written. -/
  expression : Expr
  /-- Whether the term is {lit}`DESC`; {lean}`false` for {lit}`ASC` or no direction. -/
  descending : Bool
  deriving Repr, BEq

/-! Subqueries and compound {lit}`SELECT` terms as written (ADR 0018, D1; ADR 0019, D3). A
statement lists its subqueries in the order of their text, and an expression or a compound names
a subquery by its index in that list. -/


/-- The name and optional column list of a WITH definition. Its query is a
{lit}`Subquery` in the statement's list, and that query's parent identifies the scope
that declares the name. Use {lean}`(none : Option (List Identifier))` to derive names
from the query, as in {lit}`WITH c AS (SELECT 1 AS x)`. -/
structure CommonTable where
  /-- The CTE name, compared without ASCII letter case. -/
  name : Identifier
  /-- Explicit output names, or none to derive them from the result columns. -/
  columns : Option (List Identifier) := none
  deriving Repr, BEq, DecidableEq

/-- The terms of a compound {lit}`SELECT` as written (ADR 0019, D3): the left-most term, then each
operator with the term on its right, in written order. Each term is a {lit}`SELECT` of the
statement's list of subqueries, named by its index; its parent is the query that holds the
compound. For example, {lit}`SELECT 1 UNION SELECT 2` lists the two terms as subqueries 0 and 1,
and its terms are {lean}`({ first := 0, rest := [(.union, 1)] } : Compound)`. -/
structure Compound where
  /-- The index of the left-most term. -/
  first : Nat
  /-- Each operator with the index of the term on its right, from left to right. -/
  rest : List (CompoundOperator × Nat)
  deriving Repr, BEq, DecidableEq

/-- A subquery of a statement as written (ADR 0018, D1): its clauses, as those of
{lit}`Syntax.Statement.select`, and the query around it, an earlier subquery by its index in
the statement's list or {lean}`(none : Option Nat)` for the statement's query. The frontend
lists the subqueries in the order of their text, so a subquery comes after the query around
it; an expression names a subquery by its index ({lit}`Expr.exists`, {lit}`Expr.inQuery`,
{lit}`Expr.subquery`). A compound subquery has no columns and no {lit}`FROM`, and its
{lit}`compound` names its terms, whose parent is the compound subquery; its {lit}`ORDER BY`,
{lit}`LIMIT` and {lit}`OFFSET` are those of the compound. -/
structure Subquery where
  /-- The result columns. -/
  columns : List ResultColumn
  /-- The first table of {lit}`FROM`, or none without {lit}`FROM`. -/
  source : Option TableReference
  /-- The joins after the first table, in order. -/
  joins : List Join
  /-- The {lit}`WHERE` condition. -/
  filter : Option Expr
  /-- The {lit}`GROUP BY` terms. -/
  groupBy : List Expr
  /-- The {lit}`ORDER BY` terms. -/
  orderBy : List OrderTerm
  /-- The {lit}`LIMIT` expression. -/
  limit : Option Expr
  /-- The {lit}`OFFSET` expression. -/
  offset : Option Expr
  /-- The index of the subquery around this one, or none for the statement's query. -/
  parent : Option Nat
  /-- The {lit}`HAVING` condition (ADR 0018, D3). -/
  having : Option Expr := none
  /-- Whether the query is {lit}`SELECT DISTINCT`. -/
  distinct : Bool := false
  /-- The terms of a compound subquery ({name}`Compound`), or {lean}`(none : Option Compound)`
  for one {lit}`SELECT`. -/
  compound : Option Compound := none
  /-- A WITH definition declared in the parent query's scope. Definitions are templates:
  resolution copies the body separately at each use and ignores unused bodies.
  Use {lean}`(none : Option CommonTable)` for an ordinary expression or FROM subquery. -/
  commonTable : Option CommonTable := none
  deriving Repr, BEq

/-- The {lit}`SELECT` that feeds an {lit}`INSERT` (ADR 0017, S6; ADR 0019, D4): the clauses,
the subqueries and the compound of {lit}`Syntax.Statement.select`, in the same order, so that
a path inside the source is the path inside a {lit}`SELECT` statement below the source's step of the
INSERT. The subqueries are those of the whole INSERT, including its ordinary {lit}`WITH`
definitions, in the order of their text. For example, {lit}`INSERT INTO t SELECT 1` has a body with one result
column, no {lit}`FROM` and no other clause. -/
structure SelectBody where
  /-- The result columns. -/
  columns : List ResultColumn
  /-- The first table of {lit}`FROM`, or none without {lit}`FROM`. -/
  source : Option TableReference
  /-- The joins after the first table, in order. -/
  joins : List Join
  /-- The {lit}`WHERE` condition. -/
  filter : Option Expr
  /-- The {lit}`GROUP BY` terms. -/
  groupBy : List Expr
  /-- The {lit}`ORDER BY` terms. -/
  orderBy : List OrderTerm
  /-- The {lit}`LIMIT` expression. -/
  limit : Option Expr
  /-- The {lit}`OFFSET` expression. -/
  offset : Option Expr
  /-- The subqueries of the statement, in the order of their text ({name}`Subquery`). -/
  subqueries : List Subquery := []
  /-- The {lit}`HAVING` condition. -/
  having : Option Expr := none
  /-- Whether the query is {lit}`SELECT DISTINCT`. -/
  distinct : Bool := false
  /-- The terms of a compound query, named among the subqueries. -/
  compound : Option Compound := none
  deriving Repr, BEq

/-- The query of the body as a subquery of the statement, around which there is no query. -/
def SelectBody.query (body : SelectBody) : Subquery :=
  { columns := body.columns, source := body.source, joins := body.joins, filter := body.filter,
    groupBy := body.groupBy, orderBy := body.orderBy, limit := body.limit, offset := body.offset,
    parent := none, having := body.having, distinct := body.distinct, compound := body.compound }

/-! The syntax tree records foreign key actions before the catalog resolves the referenced tables. -/

/-- The action of {lit}`ON DELETE` or {lit}`ON UPDATE` of a foreign key, which
{lit}`PRAGMA foreign_key_list` reports; {lean}`ForeignKeyAction.noAction` without the clause.
With foreign keys off, SQLite runs no action (ADR 0014, slice 4); with them on, a write runs
it for each child row of a parent row that it deletes or whose key it changes (ADR 0018, D4). -/
inductive ForeignKeyAction where
  /-- {lit}`NO ACTION`, also without the clause. -/
  | noAction
  /-- {lit}`RESTRICT`. -/
  | restrict
  /-- {lit}`SET NULL`. -/
  | setNull
  /-- {lit}`SET DEFAULT`. -/
  | setDefault
  /-- {lit}`CASCADE`. -/
  | cascade
  deriving Repr, BEq, DecidableEq

/-! Column definitions and constraints as written, before name resolution: the parts of
CREATE TABLE and ADD COLUMN that {lit}`Syntax` uses. -/


/-- A DEFAULT expression and its source spelling. The expression determines the
value; the text preserves metadata such as {lit}`X'00ff'` versus {lit}`x'00FF'`.
For example, {lean}`({ expression := .numeric "7", sourceText := "7" } : DefaultExpression)`
is the default written as {lit}`7`. -/
structure DefaultExpression where
  /-- The expression evaluated when a column value is omitted. -/
  expression : Expr
  /-- The expression text reported by SQLite, excluding DEFAULT and its outer parentheses. -/
  sourceText : String
  deriving BEq

/-- Print a default as a constructor application so generated nested catalog terms
keep valid Lean indentation when an expression spans several lines. -/
instance : Repr DefaultExpression where
  reprPrec value prec := Repr.addAppParen
    ("Belay.Sqlite.Model.Syntax.DefaultExpression.mk " ++ reprArg value.expression ++ " " ++ reprArg value.sourceText) prec

/-- A column constraint as written. For example, {lit}`PRIMARY KEY DESC` is
{lean}`ColumnConstraint.primaryKey true`. -/
inductive ColumnConstraint where
  /-- {lit}`NOT NULL [ON CONFLICT algorithm]`; {lean}`(none : Option ConflictAlgorithm)`
  without the clause. -/
  | notNull (algorithm : Option ConflictAlgorithm := none)
  /-- {lit}`PRIMARY KEY [ASC | DESC] [ON CONFLICT algorithm] [AUTOINCREMENT]`. The flags
  default to ordinary allocation when {lit}`AUTOINCREMENT` is absent. The first flag records {lit}`DESC`. -/
  | primaryKey (descending : Bool) (algorithm : Option ConflictAlgorithm := none) (autoIncrement : Bool := false)
  /-- {lit}`UNIQUE [ON CONFLICT algorithm]`. -/
  | unique (algorithm : Option ConflictAlgorithm := none)
  /-- {lit}`DEFAULT` with its expression and its source text, excluding DEFAULT
  and any outer parentheses belonging to the DEFAULT production. -/
  | default (value : Expr) (sourceText : String)
  /-- {lit}`COLLATE name`, with the collation name as written (ADR 0014, slice 3). -/
  | collate (name : Identifier)
  /-- {lit}`CHECK (condition)` with the label that SQLite reports when it fails: the name of
  the {lit}`CONSTRAINT name` in effect, else the source text between the parentheses
  without outer white space, dequoted when it starts with a quote (ADR 0014, slice 4). The
  {lit}`text` is that source text with the places of its name tokens, which a rename rewrites; it is
  empty when a {lit}`CONSTRAINT name` gives the label. -/
  | check (condition : Expr) (label : String) (text : SourceText := {})
  /-- {lit}`REFERENCES table [(columns)]` with its {lit}`ON DELETE` and {lit}`ON UPDATE`
  actions; the other clauses do not show in {lit}`PRAGMA foreign_key_list` (ADR 0014,
  slice 4). -/
  | references (table : Identifier) (columns : List Identifier) (onDelete onUpdate : ForeignKeyAction)
  /-- {lit}`[GENERATED ALWAYS] AS (expression) [kind]` with the kind word as written, none
  without one; resolution reads {lit}`VIRTUAL` and {lit}`STORED` with ASCII case ignored
  (ADR 0014, slice 5). -/
  | generated (expression : Expr) (kind : Option Identifier)
  /-- A deferral clause, which sets whether the last foreign key of the table so far is
  deferred, as SQLite's {lit}`sqlite3DeferForeignKey` does: true only for
  {lit}`DEFERRABLE INITIALLY DEFERRED` (ADR 0018, D4). -/
  | deferral (deferred : Bool)
  deriving Repr, BEq

/-- One column of CREATE TABLE or ADD COLUMN. Use {lean}`(none : Option String)`
for a column without a declared type. -/
structure ColumnDefinition where
  /-- The column name as written. -/
  name : Identifier
  /-- The declared type text as written, for example {lit}`VARCHAR(10)`. -/
  declaredType : Option String
  /-- The column constraints in written order. -/
  constraints : List ColumnConstraint
  deriving Repr, BEq

/-- A table constraint of CREATE TABLE, with column names as written. -/
inductive TableConstraint where
  /-- {lit}`PRIMARY KEY (columns [AUTOINCREMENT]) [ON CONFLICT algorithm]`. Use the default
  {lean}`false` for ordinary allocation. -/
  | primaryKey (columns : List Identifier) (algorithm : Option ConflictAlgorithm := none) (autoIncrement : Bool := false)
  /-- {lit}`UNIQUE (columns) [ON CONFLICT algorithm]`. -/
  | unique (columns : List Identifier) (algorithm : Option ConflictAlgorithm := none)
  /-- {lit}`CHECK (condition)` with its label, as for {name}`ColumnConstraint.check`. SQLite
  ignores an {lit}`ON CONFLICT` clause of a table CHECK (ADR 0014, slice 4). -/
  | check (condition : Expr) (label : String) (text : SourceText := {})
  /-- {lit}`FOREIGN KEY (columns) REFERENCES table [(referenced)]` with its actions, as for
  {name}`ColumnConstraint.references`; {lit}`referenced` is empty without a column list. -/
  | foreignKey (columns : List Identifier) (table : Identifier) (referenced : List Identifier)
      (onDelete onUpdate : ForeignKeyAction)
  /-- The deferral clause of the {lit}`FOREIGN KEY` before it, as for
  {name}`ColumnConstraint.deferral`. -/
  | deferral (deferred : Bool)
  deriving Repr, BEq

end Syntax

/-- The value of an integer literal, possibly negated; {lean}`(none : Option Int)`
for any other expression. -/
def integerLiteral : Syntax.Expr → Option Int
  | .numeric text => (numericValue text false).integer?
  | .negate operand => match operand with
    | .numeric text => (numericValue text true).integer?
    | .null | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .negate _ | .positive _
    | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
    | .qualified .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
    | .concatenate .. | .raise .. => none
  | .null | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .positive _ | .compare ..
  | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
  | .qualified .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
    | .concatenate .. | .raise .. => none

/-! The decision procedure uses the equality theorem to compare syntax trees during preparation. -/

mutual
/-- Whether two expressions are the same as written: the same constructor with the same
parts. -/
def Syntax.Expr.same : Syntax.Expr → Syntax.Expr → Bool
  | .null, .null => true
  | .numeric a, .numeric b | .currentTime a, .currentTime b | .callStar a, .callStar b => a == b
  | .string a, .string b | .blob a, .blob b => a == b
  | .identifier a q, .identifier b r => a == b && q == r
  | .qualified s c a, .qualified t d b => s == t && c == d && a == b
  | .negate a, .negate b | .positive a, .positive b | .not a, .not b => a.same b
  | .compare o a b, .compare p c d => o == p && a.same c && b.same d
  | .arithmetic o a b, .arithmetic p c d => o == p && a.same c && b.same d
  | .and a b, .and c d | .or a b, .or c d | .concatenate a b, .concatenate c d => a.same c && b.same d
  | .isNull a n, .isNull b m => n == m && a.same b
  | .call n xs, .call m ys => n == m && Syntax.Expr.sameList xs ys
  | .cast a t, .cast b u => t == u && a.same b
  | .collate a n, .collate b m => n == m && a.same b
  | .exists i, .exists j | .subquery i, .subquery j | .parameter i, .parameter j => i == j
  | .inQuery a i n, .inQuery b j m => i == j && n == m && a.same b
  | .inList a xs n, .inList b ys m => n == m && a.same b && Syntax.Expr.sameList xs ys
  | .between a l h n, .between b k g m => n == m && a.same b && l.same k && h.same g
  | .caseOf xs n, .caseOf ys m => n == m && Syntax.Expr.sameList xs ys
  | .raise k none, .raise l none => k == l
  | .raise k (some a), .raise l (some b) => k == l && a.same b
  | .raise _ none, .raise _ (some _) | .raise _ (some _), .raise _ none => false
  | .null, _ | .numeric _, _ | .string _, _ | .blob _, _ | .parameter _, _ | .currentTime _, _ | .identifier .., _ | .qualified .., _
  | .negate _, _ | .positive _, _ | .compare .., _ | .and .., _ | .or .., _ | .not _, _ | .isNull .., _
  | .callStar _, _ | .call .., _ | .arithmetic .., _ | .cast .., _ | .collate .., _ | .exists _, _
  | .inQuery .., _ | .subquery _, _ | .inList .., _ | .between .., _ | .caseOf .., _ | .concatenate .., _
  | .raise .., _ => false

/-- Whether two lists of expressions are the same, item by item ({name}`Syntax.Expr.same`). -/
def Syntax.Expr.sameList : List Syntax.Expr → List Syntax.Expr → Bool
  | [], [] => true
  | a :: xs, b :: ys => a.same b && Syntax.Expr.sameList xs ys
  | _, _ => false
end

/-- For every two expressions, they are the same ({name}`Syntax.Expr.same`) exactly when they are
equal. Proof sketch: induction over the first expression, its lists and its optional parts;
each constructor of the second is the same exactly when its parts are equal, by the induction
hypotheses. -/
theorem Syntax.Expr.same_iff (a : Syntax.Expr) : ∀ b, a.same b = true ↔ a = b := by
  induction a using Syntax.Expr.rec
      (motive_2 := fun xs => ∀ ys, Syntax.Expr.sameList xs ys = true ↔ xs = ys)
      (motive_3 := fun x => ∀ e, x = some e → ∀ b, e.same b = true ↔ e = b)
  case raise kind message ih =>
    intro b
    cases b with
    | raise other otherMessage =>
      cases message <;> cases otherMessage <;> simp_all [Syntax.Expr.same]
    | _ => simp [Syntax.Expr.same]
  case none => rename_i _ h _; cases h
  case some => rename_i _ inner _ h b; cases h; exact inner b
  all_goals first
    | (intro b; cases b <;> simp_all [Syntax.Expr.same, and_assoc, and_comm, and_left_comm])
    | (rename_i ys; cases ys <;> simp_all [Syntax.Expr.sameList])

/-- Equality of expressions as written, decided by {name}`Syntax.Expr.same`, which the kernel
reduces in proofs (the type is nested, so no derived instance exists). -/
instance : DecidableEq Syntax.Expr := fun a b => decidable_of_iff _ (Syntax.Expr.same_iff a b)

/-! Statements as written, before name resolution, built from the expressions and clauses
above. Names are the decoded identifier text, with their case kept; omitted
parts are {lit}`none`. -/

namespace Syntax

/-- What an {lit}`ON CONFLICT` clause of INSERT does with a row that conflicts. -/
inductive ConflictAction where
  /-- {lit}`DO NOTHING`: skip the row. -/
  | nothing
  /-- {lit}`DO UPDATE SET assignments [WHERE filter]`: update the existing row. -/
  | update (assignments : List (Identifier × Expr)) (filter : Option Expr)
  deriving Repr, BEq

/-- One {lit}`ON CONFLICT [(target)] action` clause of INSERT. The target is a list of
column names as written, or {lean}`(none : Option (List Identifier))` for a clause without
target. -/
structure ConflictClause where
  /-- The target column names, or none. -/
  target : Option (List Identifier)
  /-- The action. -/
  action : ConflictAction
  deriving Repr, BEq

/-- The table options of CREATE TABLE ({lit}`table_option_set`). Use {lean}`({} : TableOptions)`
for a table without options. -/
structure TableOptions where
  /-- {lit}`WITHOUT ROWID`. -/
  withoutRowid : Bool := false
  /-- {lit}`STRICT` (ADR 0014, slice 6). -/
  strict : Bool := false
  deriving Repr, BEq

deriving instance DecidableEq for ResultColumn, OrderTerm, TableReference, Join, Subquery
deriving instance DecidableEq for ConflictAction, ConflictClause

/-- When a trigger runs, relative to the write of its row (ADR 0018, D5). -/
inductive TriggerTime where
  /-- {lit}`BEFORE`, also without a time. -/
  | before
  /-- {lit}`AFTER`. -/
  | after
  deriving Repr, DecidableEq

/-- The event of a trigger: {lit}`INSERT`, {lit}`UPDATE` with the columns of {lit}`UPDATE OF`
(empty for every {lit}`UPDATE`), or {lit}`DELETE`. -/
inductive TriggerEvent where
  /-- {lit}`INSERT`. -/
  | insert
  /-- {lit}`UPDATE [OF columns]`, with the column names as written; empty without
  {lit}`OF`. -/
  | update (columns : List Identifier)
  /-- {lit}`DELETE`. -/
  | delete
  deriving Repr, DecidableEq

/-- One statement of a trigger's body as written: an INSERT with {lit}`VALUES` rows, an UPDATE,
a DELETE or a SELECT, each as the statement of the same name, without {lit}`RETURNING`, which
a trigger's body cannot have (ADR 0018, D5). -/
inductive BodyStatement where
  /-- An INSERT, as {lit}`Statement.insert`. -/
  | insert (table : Identifier) (columns : Option (List Identifier)) (rows : List (List Expr))
      (conflicts : List ConflictClause) (algorithm : Option ConflictAlgorithm := none)
      (subqueries : List Subquery := [])
  /-- An UPDATE, as {lit}`Statement.update`. -/
  | update (table : Identifier) (assignments : List (Identifier × Expr)) (filter : Option Expr)
      (subqueries : List Subquery := [])
  /-- A DELETE, as {lit}`Statement.delete`. -/
  | delete (table : Identifier) (filter : Option Expr) (subqueries : List Subquery := [])
  /-- A SELECT, as {lit}`Statement.select`. -/
  | select (columns : List ResultColumn) (source : Option TableReference) (joins : List Join) (filter : Option Expr)
      (groupBy : List Expr) (orderBy : List OrderTerm) (limit : Option Expr) (offset : Option Expr)
      (subqueries : List Subquery := []) (having : Option Expr := none) (distinct : Bool := false)
  deriving Repr, BEq, DecidableEq

/-- Which access mode the program requests at {lit}`BEGIN`. Keep the omitted mode
distinct from an explicit {lit}`DEFERRED` for faithful syntax records. -/
inductive BeginMode where
  /-- No mode keyword. Defer access until the first database operation. -/
  | plain
  /-- Wait until a database operation needs access. -/
  | deferred
  /-- Reserve write access at the start of the transaction. -/
  | immediate
  /-- Request exclusive access in rollback journal mode. -/
  | exclusive
  deriving Repr, BEq, DecidableEq

/-- One statement as written. For example, {lit}`COMMIT` is
{lean}`Statement.commit`. The optional {lit}`schema` qualifies the object name.
On CREATE, {lit}`temporary` retains TEMP or TEMPORARY and {lit}`targetSchema`
qualifies the table after ON independently of the trigger name. -/
inductive Statement where
  /-- Store an unresolved view body, with optional output names and indexed subqueries.
  Use {lean}`(none : Option (List Identifier))` to derive names when the view is used. -/
  | createView (name : Identifier) (ifNotExists : Bool) (columns : Option (List Identifier))
      (query : Subquery) (subqueries : List Subquery := []) (schema temporary : Option Identifier := none)
  /-- CREATE TABLE AS SELECT with the original query and nested queries.
  A missing body denotes a grammatically valid source outside the frontend
  language. An IF NOT EXISTS no-op can skip its translation. -/
  | createTableAs (name : Identifier) (query : Option Subquery) (subqueries : List Subquery := [])
      (ifNotExists : Bool := false) (schema temporary : Option Identifier := none)
  /-- {lit}`CREATE TABLE [IF NOT EXISTS] name (columns, constraints) options`. With
  {lit}`ifNotExists`, a table or a view of the name makes the statement a no-op; use false for
  a statement without the clause. -/
  | createTable (name : Identifier) (columns : List ColumnDefinition)
      (constraints : List TableConstraint) (options : TableOptions := {}) (ifNotExists : Bool := false)
      (schema temporary : Option Identifier := none)
  /-- {lit}`CREATE [UNIQUE] INDEX [IF NOT EXISTS] name ON table (terms) [WHERE filter]`: each key
  term is an expression with its sort order, and the filter is none for an index of every row.
  With {lit}`ifNotExists`, an index of the name makes the statement a no-op; use false for a
  statement without the clause. -/
  | createIndex (name : Identifier) (unique : Bool) (table : Identifier) (terms : List OrderTerm)
      (filter : Option Expr) (ifNotExists : Bool := false) (schema : Option Identifier := none)
  /-- {lit}`ALTER TABLE table ADD COLUMN column`. -/
  | addColumn (table : Identifier) (column : ColumnDefinition) (schema : Option Identifier := none)
  /-- {lit}`ALTER TABLE table RENAME TO newName` (ADR 0019, D4). The table is path step 0 and the
  new name step 1. SQLite always writes the new name quoted into the stored text, so the form needs
  no quoting flag. -/
  | renameTable (table newName : Identifier) (schema : Option Identifier := none)
  /-- {lit}`ALTER TABLE table RENAME [COLUMN] column TO newName` (ADR 0019, D4). The table is path
  step 0, the column step 1 and the new name step 2. {lit}`columnToken` is the old column name as the
  statement spells it, with its quotes, because SQLite prints that token in
  {lit}`no such column: "token"`. {lit}`quoted` is true when the new name is written with a
  quote, which makes SQLite quote it in every stored text that it rewrites. -/
  | renameColumn (table column newName : Identifier) (columnToken : String) (quoted : Bool)
      (schema : Option Identifier := none)
  /-- {lit}`ALTER TABLE table DROP [COLUMN] column` (ADR 0019, D4). The table is path step 0 and the
  column step 1. {lit}`columnToken` is the column name as the statement spells it, with its quotes,
  because SQLite prints that token in {lit}`no such column: "token"` and in the errors of a column that
  the table cannot lose. -/
  | dropColumn (table column : Identifier) (columnToken : String) (schema : Option Identifier := none)
  /-- {lit}`DROP TABLE [IF EXISTS] name` (ADR 0014, slice 7); {lit}`ifExists` is true with
  {lit}`IF EXISTS`. -/
  | dropTable (name : Identifier) (ifExists : Bool) (schema : Option Identifier := none)
  /-- {lit}`DROP VIEW [IF EXISTS] name`; the definition need not resolve to be dropped. -/
  | dropView (name : Identifier) (ifExists : Bool) (schema : Option Identifier := none)
  /-- {lit}`DROP INDEX [IF EXISTS] name` (ADR 0014, slice 7); {lit}`ifExists` is true with
  {lit}`IF EXISTS`. -/
  | dropIndex (name : Identifier) (ifExists : Bool) (schema : Option Identifier := none)
  /-- {lit}`BEGIN` with its optional access mode. -/
  | begin (mode : BeginMode := .plain)
  /-- {lit}`COMMIT` or {lit}`END`. -/
  | commit
  /-- {lit}`ROLLBACK`. -/
  | rollback
  /-- {lit}`INSERT INTO table [(columns)] VALUES rows` and its {lit}`ON CONFLICT`
  clauses in written order; a missing column list is
  {lean}`(none : Option (List Identifier))`, and an INSERT without clauses has
  {lean}`([] : List ConflictClause)`. The algorithm of {lit}`INSERT OR algorithm` or of
  {lit}`REPLACE INTO` is {lit}`algorithm`, {lean}`(none : Option ConflictAlgorithm)` without
  one. The {lit}`RETURNING` columns are {lit}`returning`, empty without the clause. The
  subqueries of the statement are {lit}`subqueries`, as for {lit}`SELECT`. -/
  | insert (table : Identifier) (columns : Option (List Identifier)) (rows : List (List Expr))
      (conflicts : List ConflictClause) (algorithm : Option ConflictAlgorithm := none)
      (returning : List ResultColumn := []) (subqueries : List Subquery := []) (schema : Option Identifier := none)
  /-- {lit}`INSERT INTO table [(columns)] SELECT ...` and {lit}`REPLACE INTO table ... SELECT ...`
  (ADR 0017, S6; ADR 0019, D4): the rows of the query, in the written {lit}`source`, are the
  rows to insert. The other parts are those of {lit}`insert`, at the same steps of a path: the
  table 0, the columns 1, the source 2, the clauses 3, the algorithm 4 and {lit}`RETURNING` 5.
  The subqueries of the statement are those of the source ({name}`SelectBody`). -/
  | insertSelect (table : Identifier) (columns : Option (List Identifier)) (source : SelectBody)
      (conflicts : List ConflictClause) (algorithm : Option ConflictAlgorithm := none)
      (returning : List ResultColumn := []) (schema : Option Identifier := none)
  /-- {lit}`UPDATE table [AS alias] SET assignments [WHERE filter] [RETURNING columns]`, with the
  subqueries of the statement, as for {lit}`SELECT`. Use {lean}`none` for no alias.
  For {lit}`t AS x`, expressions see {lit}`x` and {lit}`RETURNING` sees {lit}`t`. -/
  | update (table : Identifier) (assignments : List (Identifier × Expr)) (filter : Option Expr)
      (returning : List ResultColumn := []) (subqueries : List Subquery := []) (alias : Option Identifier := none)
      (schema : Option Identifier := none)
  /-- {lit}`DELETE FROM table [AS alias] [WHERE filter] [RETURNING columns]`, with the subqueries of the
  statement, as for {lit}`SELECT`. Use {lean}`none` for no alias.
  For {lit}`t AS x`, expressions see {lit}`x` and {lit}`RETURNING` sees {lit}`t`. -/
  | delete (table : Identifier) (filter : Option Expr) (returning : List ResultColumn := [])
      (subqueries : List Subquery := []) (alias : Option Identifier := none) (schema : Option Identifier := none)
  /-- {lit}`SELECT columns FROM source joins [WHERE filter] [GROUP BY terms] [ORDER BY terms]
  [LIMIT limit [OFFSET offset]]`: the first table of {lit}`FROM` and the joins after it, in
  order; one table has no joins, and a {lit}`SELECT` without {lit}`FROM` has
  {lean}`(none : Option TableReference)` and no joins. An omitted clause is {lit}`none` or
  an empty list;
  {lit}`LIMIT offset, limit` gives both expressions. The subqueries of the statement are
  {lit}`subqueries`, in the order of their text ({name}`Subquery`); empty without one. The
  {lit}`HAVING` condition is {lit}`having` and {lit}`SELECT DISTINCT` has {lit}`distinct`
  (ADR 0018, D3). A compound {lit}`SELECT` (ADR 0019, D3) has no columns and no {lit}`FROM`,
  and {lit}`compound` names its terms among the subqueries ({name}`Compound`), each with the
  statement's query as its parent; its {lit}`ORDER BY`, {lit}`LIMIT` and {lit}`OFFSET` are
  those of the compound. Use {lean}`(none : Option Compound)` for one {lit}`SELECT`. -/
  | select (columns : List ResultColumn) (source : Option TableReference) (joins : List Join) (filter : Option Expr)
      (groupBy : List Expr) (orderBy : List OrderTerm) (limit : Option Expr) (offset : Option Expr)
      (subqueries : List Subquery := []) (having : Option Expr := none) (distinct : Bool := false)
      (compound : Option Compound := none)
  /-- A {lit}`PRAGMA` statement ({name}`Pragma`; ADR 0018, D4; ADR 0019, D2). -/
  | pragma (pragma : Pragma) (schema : Option Identifier := none)
  /-- {lit}`CREATE TRIGGER [IF NOT EXISTS] name time event ON table [FOR EACH ROW] [WHEN
  condition] BEGIN body END` (ADR 0018, D5), with the statements of the body in order;
  {lit}`ifNotExists` is true with {lit}`IF NOT EXISTS`. -/
  | createTrigger (name : Identifier) (ifNotExists : Bool) (time : TriggerTime) (event : TriggerEvent)
      (table : Identifier) (condition : Option Expr) (body : List BodyStatement) (schema temporary targetSchema : Option Identifier := none)
  /-- {lit}`DROP TRIGGER [IF EXISTS] name` (ADR 0018, D5). -/
  | dropTrigger (name : Identifier) (ifExists : Bool) (schema : Option Identifier := none)
  deriving Repr, BEq

/-- The statement of the same form as a body statement, without {lit}`RETURNING`, which
resolution reads as any other statement. -/
def BodyStatement.statement : BodyStatement → Statement
  | .insert table columns rows conflicts algorithm subqueries =>
    .insert table columns rows conflicts algorithm [] subqueries
  | .update table assignments filter subqueries => .update table assignments filter [] subqueries
  | .delete table filter subqueries => .delete table filter [] subqueries
  | .select columns source joins filter groupBy orderBy limit offset subqueries having distinct =>
    .select columns source joins filter groupBy orderBy limit offset subqueries having distinct

end Syntax

end Belay.Sqlite.Model
