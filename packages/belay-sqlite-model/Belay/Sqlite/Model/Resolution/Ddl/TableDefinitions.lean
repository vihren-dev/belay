module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.NameTrace
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.Aggregates
import Belay.Sqlite.Model.Resolution.Select.Functions
import Belay.Sqlite.Model.Resolution.Select.Operands
import Belay.Sqlite.Model.Resolution.Write.Assignments
import Belay.Sqlite.Model.Resolution.Write.ConflictPolicy

public section

set_option doc.verso true

/-! Table definitions preserve key positions and the order of constraints. -/

namespace Belay.Sqlite.Model
/-- The positions of key columns, or {lit}`no such column: %s` for the first name
that no column has. -/
def keyPositions (columns : List CatalogColumn) : List Identifier → Except ExprError (List Nat)
  | [] => .ok []
  | name :: rest => match columnPosition columns name with
    | some position => (keyPositions columns rest).map (position :: ·)
    | none => .error (.noSuchColumn name)

/-- Apply the function to the last element of a list; an empty list stays empty. -/
def updateLast (items : List α) (change : α → α) : List α :=
  match items with
  | [] => []
  | [last] => [change last]
  | first :: rest => first :: updateLast rest change

/-! Schema definitions retain the declared spelling of each referenced column. -/

/-- Whether a column name of a text is exactly the declared name of the column that it finds: the same
bytes and no double quote. A name that finds no column is exact, because it is no reference to a column. -/
def spelledAsDeclared (columns : List CatalogColumn) (name : Identifier) (quote : Syntax.QuoteKind) : Bool :=
  quote != .double && match columnPosition columns name with
    | some position => (columns[position]?.map (·.name == name)).getD false
    | none => true

mutual
/-- Whether every column name of an expression is spelled as the column is declared
({name}`spelledAsDeclared`). A qualified name, a subquery and a RAISE are not exact, because the error
of SQLite prints more than the column name for them. -/
def Syntax.Expr.spelledAsDeclared (columns : List CatalogColumn) : Syntax.Expr → Bool
  | .identifier name quote => Belay.Sqlite.Model.spelledAsDeclared columns name quote
  | .qualified .. | .exists _ | .subquery _ | .inQuery .. | .raise .. => false
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right | .concatenate left right =>
    left.spelledAsDeclared columns && right.spelledAsDeclared columns
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _ | .collate operand _ =>
    operand.spelledAsDeclared columns
  | .call _ arguments => Syntax.Expr.allSpelledAsDeclared columns arguments
  | .inList operand values _ =>
    operand.spelledAsDeclared columns && Syntax.Expr.allSpelledAsDeclared columns values
  | .between operand low high _ =>
    operand.spelledAsDeclared columns && low.spelledAsDeclared columns && high.spelledAsDeclared columns
  | .caseOf operands _ => Syntax.Expr.allSpelledAsDeclared columns operands
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .callStar _ => true

/-- Whether every expression of the list is spelled as the columns are declared. -/
def Syntax.Expr.allSpelledAsDeclared (columns : List CatalogColumn) : List Syntax.Expr → Bool
  | [] => true
  | argument :: rest => argument.spelledAsDeclared columns && Syntax.Expr.allSpelledAsDeclared columns rest
end

/-- Whether the key terms and the filter of an index are spelled as the columns of its table are
declared. -/
def indexSpelledAsDeclared (columns : List CatalogColumn) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr) : Bool :=
  terms.all (·.expression.spelledAsDeclared columns) && (filter.map (·.spelledAsDeclared columns)).getD true

/-! The statistics tables of ANALYZE, which a catalog description may contain although their names are
reserved. -/

/-- The exact statistics tables that ANALYZE creates, which a catalog description may contain. -/
def statisticsTable (name : Identifier) (columns : List Syntax.ColumnDefinition)
    (constraints : List Syntax.TableConstraint) : Bool :=
  let plain := fun (names : List Identifier) => columns == names.map fun column =>
    { name := column, declaredType := none, constraints := [] }
  constraints.isEmpty && (statisticsColumns name.folded).any plain

/-! Resolution checks references in generated column expressions. -/

/-- The issue of a resolved generated expression, or none: a {lit}`CURRENT_TIME`,
{lit}`CURRENT_DATE` or {lit}`CURRENT_TIMESTAMP` is SQLite's
{name}`ExprError.nondeterministicGenerated`; a date and time function, whose {lit}`'now'`
SQLite refuses only when it writes a row, and a JSON function or another function whose
evaluation can fail ({name}`Resolved.Expr.isFallibleCall`), are
{name}`RestrictionKind.generatedFunction`. -/
def generatedIssue (resolved : Resolved.Expr) : Option ValueIssue :=
  if resolved.any Resolved.Expr.isNow then some (.prepare .nondeterministicGenerated)
  else if resolved.any Resolved.Expr.isDateCall || resolved.any Resolved.Expr.isFallibleCall then
    some (.restriction [] .generatedFunction)
  else none

/-- One generated expression over the scope: a parameter is
{name}`ExprError.parameterInGenerated` in SQLite's order ({name}`prohibitParameter`); a qualified name is
{name}`ExprError.qualifiedGenerated`; a call of a function that is not deterministic is
{name}`ExprError.nondeterministicGenerated` where SQLite's walk finds no other error
({name}`prohibitNondeterministic`); else the resolved operand and its {name}`generatedIssue`. -/
def resolveGeneratedExpression (dqs : Bool) (scope : Scope) (expression : Syntax.Expr) :
    Except ValueIssue Resolved.Expr := do
  prohibitParameter dqs scope .parameterInGenerated expression
  if expression.hasQualifiedName then
    match resolveOperand dqs scope {} true expression with
    | .error (.prepare (.noSuchColumn name)) => throw (.prepare (.noSuchColumn name))
    | _ => throw (.prepare .qualifiedGenerated)
  prohibitNondeterministic dqs scope .nondeterministicGenerated expression
  let (resolved, _) ← resolveOperand dqs scope {} true expression
  match generatedIssue resolved with
  | some issue => .error issue
  | none => .ok resolved

/-! Literal defaults shared by INSERT and column extension. Resolution evaluates a written
default once ({lit}`resolveColumnDefault`) and stores the result in the catalog
({lit}`ColumnDefault`); {lit}`defaultValue` reads the stored INSERT value. -/
/-- The value that an INSERT gives an omitted column, before affinity applies: NULL without a
default, the stored literal or negated boolean value, SQLite's {lit}`hex literal too big`
for an oversized hexadecimal default, and a model restriction for a clock or resolved expression default,
whose value the execution gives instead ({lit}`omittedCell`). INSERT's full-row
construction applies the column's affinity after this value. -/
def defaultValue (column : CatalogColumn) : Except ValueIssue Value :=
  match column.defaultValue with
  | none => .ok .null
  | some { form := .literal (.value value) _, .. } => .ok value
  | some { form := .negatedBoolean operand, .. } => .ok (truth (!operand))
  | some { form := .literal (.hexLiteralTooBig text) _, .. } => .error (.prepare (.hexLiteralTooBig text))
  | some { form := .clock _, .. } | some { form := .expression _, .. } => .error (.restriction [] .unmodeledDefault)

/-! The inputs of statement resolution, the result of one statement, and the
predicates on names and constraints that several statements share. -/

/-- Resolve a scalar DEFAULT with no table, parameter or subquery input.
For example {lit}`unixepoch() * 1000` keeps the clock dependency until INSERT.
SQLite requires {name}`constantDefault`. The model handles literals separately
for old-row conversion. It excludes run values. It admits a fallible call only if
it can check that the closed call succeeds without a clock. -/
def expressionDefaultForm (value : Syntax.Expr) : Option DefaultForm := do
  match value with
  | .currentTime keyword => return .clock (timeKeywordNamed keyword)
  | .not (.identifier name .none) =>
    guard (booleanKeywordName name)
    return .negatedBoolean (name.isKeyword (bytes! "true"))
  | _ =>
    guard (constantDefault value)
    let .error (.restriction ..) := literalDefault value | none
    let .ok (term, _) := resolveOperand false [] { later := [] } true value | none
    guard (!term.readsRunValue && !term.any Resolved.Expr.namesSubquery)
    if term.readsClock then guard (!term.any Resolved.Expr.isFallibleCall)
    else guard (!term.mayFailOn (.plain 0) [])
    return .expression term

/-- Whether the model describes a catalog default: a literal whose value or
SQLite preparation error is modeled, or a supported expression ({name}`expressionDefaultForm`). Constraints
without a default pass this check. -/
def Syntax.ColumnConstraint.modeledDefault : Syntax.ColumnConstraint → Bool
  | .default expression _ => (expressionDefaultForm expression).isSome || match literalDefault expression with
    | .ok _ | .error (.prepare _) => true
    | .error (.restriction ..) => false
  | .notNull _ | .primaryKey .. | .unique _ | .collate _ | .check .. | .references .. | .generated .. | .deferral _ => true

/-! The actions of a foreign key as written, which {lit}`PRAGMA foreign_key_list` reports
(ADR 0014, slice 4) and which the writes run when foreign keys are on (ADR 0018, D4). -/

namespace Syntax

/-- The name of an action as {lit}`PRAGMA foreign_key_list` reports it, for example
{lit}`SET NULL`. -/
def ForeignKeyAction.sqlName : ForeignKeyAction → String
  | .noAction => "NO ACTION"
  | .restrict => "RESTRICT"
  | .setNull => "SET NULL"
  | .setDefault => "SET DEFAULT"
  | .cascade => "CASCADE"

end Syntax

/-! The column names used when resolving {lit}`PRAGMA foreign_key_check`. -/

/-- The names of the columns of {lit}`PRAGMA foreign_key_check`. -/
def foreignKeyCheckNames : List String := ["table", "rowid", "parent", "fkid"]

/-! CHECK constraint resolution records names and preserves the constraint text. -/

/-- The model restriction of a resolved CHECK condition, or none: a time keyword or a date
and time function, which can give another value on each evaluation, a call of a connection counter
({name}`Resolved.Expr.isCounter`), whose value depends on the statements that ran before, and a JSON function
or another function whose evaluation can fail ({name}`Resolved.Expr.isFallibleCall`), are {name}`RestrictionKind.checkFunction`. -/
def checkIssue (resolved : Resolved.Expr) : Option ValueIssue :=
  if resolved.any Resolved.Expr.isNow || resolved.any Resolved.Expr.isDateCall ||
      resolved.any Resolved.Expr.isCounter ||
      resolved.any Resolved.Expr.isFallibleCall then some (.restriction [] .checkFunction)
  else none

/-- What the resolver decided a name of the text of a CHECK constraint stands for, from the occurrences of the
condition: a column that it found in the table, or a qualifier that it resolved to a source; none for another
name, such as a double-quoted string. -/
def NameOccurrence.labelTarget? (occurrence : NameOccurrence) : Option LabelTarget :=
  match occurrence.role with
  | .columnReference => match occurrence.result with
    | .found [binding] => some (.column binding.column.index)
    | .found _ | .ambiguous _ | .missing .. | .source _ | .schema _ | .resultColumn _ | .declares | .compared ..
    | .unreached _ => none
  | .qualifier => match occurrence.result with
    | .source _ => some .table
    | .found _ | .ambiguous _ | .missing .. | .schema _ | .resultColumn _ | .declares | .compared ..
    | .unreached _ => none
  | .columnTarget | .tableReference | .aliasDeclaration | .resultAlias | .comparisonSite => none

/-- The name tokens of the text of a CHECK constraint that the resolver bound to the table or to a column,
by the node paths of the tokens and the occurrences of the condition ({name}`resolveOperandTraced`): no
second lookup of a spelling. -/
def checkText (dqs : Bool) (scope : Scope) (condition : Syntax.Expr) (text : Syntax.SourceText) : Option CheckText :=
  if text.text.isEmpty then none else
  let occurrences := (resolveOperandTraced dqs scope {} true condition).trace
  some { text := text.text, names := text.tokens.filterMap fun token =>
    (occurrences.findSome? fun occurrence =>
      if token.paths.contains occurrence.path then occurrence.labelTarget? else none).map fun target =>
      { start := token.start, stop := token.stop, quote := token.quote, target } }

/-- One CHECK constraint over the scope of its table: the condition, its label and the tokens of its text
({name}`checkText`). A parameter is {name}`ExprError.parameterInCheck`, in SQLite's order
({name}`prohibitParameter`). -/
def resolveCheck (dqs : Bool) (scope : Scope) (condition : Syntax.Expr) (label : String)
    (text : Syntax.SourceText := {}) : Except ValueIssue CheckConstraint := do
  prohibitParameter dqs scope .parameterInCheck condition
  let checkScope := scope.map fun source => { source with qualifier := ColumnQualifier.ignoreSchema }
  let resolved ← Belay.Sqlite.Model.condition [] (resolveOperand dqs checkScope {} true condition)
  match checkIssue resolved with
  | some issue => .error issue
  | none => .ok { condition := resolved, label, source := checkText dqs scope condition text }

/-! The catalog rules of the table options (ADR 0014, D4 and D6) that SQLite 3.51.0 applies
in {lit}`sqlite3AddColumn` and {lit}`sqlite3EndTable`: a {lit}`WITHOUT ROWID` table's key,
and a {lit}`STRICT` table's column types, the errors of its types, and the NOT NULL of its
primary-key columns. -/

/-- A table as {lit}`WITHOUT ROWID` makes it (ADR 0014, D4; {lit}`convertToWithoutRowidTable`):
no rowid alias, each primary-key column NOT NULL, with ABORT unless it declares its own
NOT NULL, and a key without the repeated occurrences of a column, which SQLite ignores
(R-03887-49864). The index of a key that was a rowid alias comes after the UNIQUE keys
({name}`CatalogTable.uniqueBeforePrimary`), because SQLite creates it last. -/
def CatalogTable.asWithoutRowid (table : CatalogTable) : CatalogTable :=
  let columns := table.columns.mapIdx fun position (column : CatalogColumn) =>
    if table.primaryKey.contains position then { column with notNull := true } else column
  { table with withoutRowid := true, rowidAlias := none, columns, primaryKey := table.primaryKey.eraseDups,
               uniqueBeforePrimary := if table.rowidAlias.isSome then table.uniqueKeys.length else table.uniqueBeforePrimary }

/-- The catalog column of a definition before its constraints apply: its name, its reported
type ({name}`reportedType`) and, in a {lit}`STRICT` table, its strict type
({name}`StrictType.ofReported`), which its affinity and its DEFAULT need (ADR 0014, D6). -/
def definedColumn (strict : Bool) (definition : Syntax.ColumnDefinition) : CatalogColumn :=
  let declaredType := reportedType definition.declaredType
  { name := definition.name, declaredType, strictType := if strict then StrictType.ofReported declaredType else none }

/-- The errors of a {lit}`STRICT` table's types (ADR 0014, D6; {lit}`sqlite3EndTable`), in
column order, or none: a column without a type is {name}`ExprError.missingDatatype`, and one
with a type that {name}`StrictType.ofReported` does not read is
{name}`ExprError.unknownDatatype`. A table that is not {lit}`STRICT` has none. -/
def strictTypeError (tableName : Identifier) (table : CatalogTable) : Option ExprError :=
  if !table.strict then none else
    table.columns.findSome? fun column => match column.declaredType, StrictType.ofReported column.declaredType with
      | _, some _ => none
      | none, none => some (.missingDatatype tableName column.name)
      | some written, none => some (.unknownDatatype tableName column.name written)

/-- The table with each primary-key column NOT NULL, with ABORT, when the table is
{lit}`STRICT` and the column is not the rowid alias and has no NOT NULL of its own, as
{lit}`sqlite3EndTable` does (R-40010-16873; checked natively with 3.51.0). For example,
{lit}`a TEXT PRIMARY KEY` of a {lit}`STRICT` table refuses NULL. A table that is not
{lit}`STRICT` is unchanged. -/
def CatalogTable.withStrictKeys (table : CatalogTable) : CatalogTable :=
  if !table.strict then table else
    { table with columns := table.columns.mapIdx fun position column =>
        if table.primaryKey.contains position && table.rowidAlias != some position && !column.notNull then
          { column with notNull := true, notNullAlgorithm := .abort }
        else column }

/-! Schema renames need the same automatic index names as integrity checks. -/

/-- The name that SQLite gives to the index number {lit}`number` of a constraint of table
{lit}`table`: {lit}`sqlite_autoindex_t_1` for the first one. -/
def autoindexName (table : Identifier) (number : Nat) : Identifier :=
  ⟨bytes! "sqlite_autoindex_" ++ table.bytes ++ [95] ++ (toString number).toUTF8.toList⟩

/-- Whether SQLite keeps an index for the primary key of the table: the table has a primary
key that is not its rowid alias. -/
def CatalogTable.primaryIndexed (table : CatalogTable) : Bool :=
  !table.primaryKey.isEmpty && !(table.rowidAlias.isSome && table.primaryKey == table.rowidAlias.toList)

/-- The keys of the indexes of the constraints of the table in the order in which SQLite
creates them, each with whether it is a {lit}`REPLACE` index and whether it is the primary
key: the UNIQUE keys, with the primary key after the first
{name}`CatalogTable.uniqueBeforePrimary` of them when it has an index
({name}`CatalogTable.primaryIndexed`). -/
def CatalogTable.constraintKeys (table : CatalogTable) : List (List Nat × Bool × Bool) :=
  let uniques := table.uniqueKeys.zipIdx.map fun (positions, index) =>
    (positions, table.uniqueAlgorithm index == some .replace, false)
  if table.primaryIndexed then
    uniques.take table.uniqueBeforePrimary ++ [(table.primaryKey, table.primaryKeyAlgorithm == some .replace, true)] ++
      uniques.drop table.uniqueBeforePrimary
  else uniques

/-! The keys of CREATE TABLE as SQLite's {lit}`sqlite3CreateIndex` builds them, checked on
native SQLite 3.51.0: a UNIQUE or PRIMARY KEY constraint (other than a rowid alias) with
the columns, in order, of an earlier one is the same index, so the table keeps one key.
Its {lit}`ON CONFLICT` algorithm is the explicit one of the two, and two different
explicit algorithms are SQLite's prepare error
{lit}`conflicting ON CONFLICT clauses specified`. -/

/-- The algorithm of two constraints that SQLite merges into one index: the explicit one,
the same one twice, or {name}`ExprError.conflictingAlgorithms` for two different
explicit ones. -/
def mergeAlgorithm (first second : Option ConflictAlgorithm) : Except ExprError (Option ConflictAlgorithm) :=
  match first, second with
  | none, other => .ok other
  | some algorithm, none => .ok (some algorithm)
  | some algorithm, some other => if algorithm = other then .ok (some algorithm) else .error .conflictingAlgorithms

/-- Add a UNIQUE key with its algorithm. A key with the columns, in order, of the primary
key (when it is no rowid alias) or of an earlier UNIQUE key is that key, with the merged
algorithm ({name}`mergeAlgorithm`); any other key is appended. -/
def addUniqueKey (table : CatalogTable) (positions : List Nat) (algorithm : Option ConflictAlgorithm) :
    Except ExprError CatalogTable :=
  if table.rowidAlias.isNone && table.primaryKey == positions then do
    let merged ← mergeAlgorithm table.primaryKeyAlgorithm algorithm
    .ok { table with primaryKeyAlgorithm := merged }
  else match table.uniqueKeys.idxOf? positions with
    | some index => do
      let merged ← mergeAlgorithm (table.uniqueAlgorithm index) algorithm
      .ok { table with uniqueAlgorithms := table.keyedUniqueAlgorithms.set index merged }
    | none => .ok { table with uniqueKeys := table.uniqueKeys ++ [positions],
                               uniqueAlgorithms := table.keyedUniqueAlgorithms ++ [algorithm] }

/-- Set the primary key with its rowid alias, direction and algorithm. A primary key that
is no rowid alias, with the columns, in order, of an earlier UNIQUE key, takes that key's
place, with the merged algorithm ({name}`mergeAlgorithm`) and the ascending direction of
that earlier index, which SQLite keeps also for {lit}`PRIMARY KEY DESC`. The keys before it
({name}`CatalogTable.uniqueBeforePrimary`) are the UNIQUE keys written before it, or those
before the key that it takes the place of. Record AUTOINCREMENT for rowid allocation. -/
def setPrimaryKey (table : CatalogTable) (positions : List Nat) (alias : Option Nat) (descending : Bool)
    (algorithm : Option ConflictAlgorithm) (autoIncrement : Bool) : Except ExprError CatalogTable :=
  let keyed := { table with primaryKey := positions, rowidAlias := alias, primaryKeyDescending := descending,
                            primaryKeyAlgorithm := algorithm, autoIncrement,
                            uniqueBeforePrimary := if alias.isSome then 0 else table.uniqueKeys.length }
  match alias, table.uniqueKeys.idxOf? positions with
  | none, some index => do
    let merged ← mergeAlgorithm (table.uniqueAlgorithm index) algorithm
    .ok { keyed with primaryKeyDescending := false, primaryKeyAlgorithm := merged, uniqueBeforePrimary := index,
                     uniqueKeys := table.uniqueKeys.eraseIdx index,
                     uniqueAlgorithms := table.keyedUniqueAlgorithms.eraseIdx index }
  | none, none | some _, _ => .ok keyed

/-! Defaults for fields absent from old records after ADD COLUMN. SQLite uses
{lit}`sqlite3ValueFromExpr` here, which differs from expression evaluation for
INSERT. Affinity conversion still uses the shared {name}`Belay.Sqlite.Model.Value.store`. -/

/-- The value that old rows read for a written default after ADD COLUMN, stored with the
affinity: numeric tokens use {name}`readNumericDefault`; other literal forms use
{name}`literalDefault`. Time and compound expressions are model restrictions. -/
def writtenReadBack (affinity : Affinity) (written : Syntax.DefaultExpression) : Except ValueIssue Value :=
  match written.expression with
  | .numeric text | .positive (.numeric text) => .ok (readNumericDefault affinity text false)
  | .negate (.numeric text) => .ok (readNumericDefault affinity text true)
  | .null | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier ..
  | .negate _ | .positive _ | .compare .. | .and .. | .or .. | .not _
  | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast .. | .qualified .. | .collate .. | .exists _
  | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. =>
    (literalDefault written.expression).map (Value.store affinity)

/-- The resolved default of a written DEFAULT for a column of the affinity
({name}`ColumnDefault`), evaluated once: a nonliteral uses {name}`expressionDefaultForm`; a
literal keeps its INSERT value ({name}`literalDefault`, or its {lit}`hex literal too big`
error) and its read-back value ({name}`writtenReadBack`). A default that the model does
not describe is {lean}`(none : Option ColumnDefault)`; resolution refuses it with a
model restriction ({lit}`modeledDefault`). -/
def resolveColumnDefault (affinity : Affinity) (written : Syntax.DefaultExpression) : Option ColumnDefault :=
  let form := (expressionDefaultForm written.expression).orElse fun _ =>
      match literalDefault written.expression, writtenReadBack affinity written with
      | .ok value, .ok readBack => some (.literal (.value value) readBack)
      | .error (.prepare (.hexLiteralTooBig text)), .ok readBack => some (.literal (.hexLiteralTooBig text) readBack)
      | .ok _, .error _ | .error _, _ => none
  form.map fun form => { form, sourceText := written.sourceText }

/-- Whether the column's default can read the clock, such as {lit}`DEFAULT CURRENT_TIMESTAMP`,
whose value depends on the statement's clock. ADD COLUMN with such a default fails on a
populated table ({lit}`Cannot add a column with non-constant default`), and INSERT gives an
omitted value the statement's clock text. -/
def CatalogColumn.clockDefault (column : CatalogColumn) : Bool :=
  match column.defaultValue with
  | some { form := .clock _, .. } => true
  | some { form := .expression term, .. } => term.readsClock
  | some { form := .literal .., .. } | some { form := .negatedBoolean _, .. } | none => false

/-- SQLite treats every supported nonliteral form as non-constant for ADD COLUMN.
A populated table cannot acquire such a column, even for {lit}`NOT TRUE`. -/
def CatalogColumn.nonConstantDefault (column : CatalogColumn) : Bool :=
  match column.defaultValue with
  | some { form := .literal .., .. } | none => false
  | some { form := .clock _, .. } | some { form := .expression _, .. }
  | some { form := .negatedBoolean _, .. } => true

/-- Read a column's default for a field absent from an old record, stored with the
column's affinity: NULL without a default, the stored read-back value of a literal
default, and a model restriction for a non-constant default, which ADD COLUMN handles
apart ({name}`CatalogColumn.nonConstantDefault`). For omitted INSERT values use
{name}`defaultValue`, whose numeric errors have different semantics. -/
def readDefaultValue (column : CatalogColumn) : Except ValueIssue Value :=
  match column.defaultValue with
  | none => .ok .null
  | some { form := .literal _ readBack, .. } => .ok (Value.store column.affinity readBack)
  | some { form := .negatedBoolean _, .. } => .error (.restriction [] .unmodeledDefault)
  | some { form := .clock _, .. } | some { form := .expression _, .. } => .error (.restriction [] .unmodeledDefault)

end Belay.Sqlite.Model
