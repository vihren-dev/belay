module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import Belay.Sqlite.Model.Resolution.Select.Aggregates
import Belay.Sqlite.Model.Resolution.Select.FunctionCalls
import Belay.Sqlite.Model.Resolution.Select.Operands
import Belay.Sqlite.Model.Resolution.Select.SyntaxExpressions

public section

set_option doc.verso true

/-! The generated columns of CREATE TABLE (ADR 0014, D5), resolved as SQLite's
{lit}`sqlite3EndTable` resolves them: after the CHECK constraints, each expression over the
table's columns alone, with aggregates as misuse, without the rowid, and under the profile's
{lit}`DQS_DDL`. Checked natively with 3.51.0. -/

namespace Belay.Sqlite.Model

/-- The expression of the generated constraint of a definition, or none. -/
def Syntax.ColumnDefinition.generatedExpression (definition : Syntax.ColumnDefinition) : Option (Nat × Syntax.Expr) :=
  definition.constraints.zipIdx.findSome? fun (constraint, item) => match constraint with
    | .generated expression _ => some (item, expression)
    | .notNull _ | .primaryKey .. | .unique _ | .default .. | .collate _ | .check .. | .references .. | .deferral _ => none

/-- The positions of the generated columns that settle when each generated column waits for
the generated columns that it reads: after one pass per generated column, a column that is
not settled is on a loop. The passes use structural recursion, so the kernel reduces them. -/
def settledGenerated (columns : List CatalogColumn) : List Nat :=
  let generated := columns.zipIdx.filterMap fun (column, position) =>
    column.generated.map fun how => (position, how.expression.reads columns.length)
  let isGenerated := fun position => generated.any (·.1 == position)
  generated.foldl (fun settled _ => generated.filterMap fun (position, reads) =>
    if reads.all fun read => !isGenerated read || settled.contains read then some position else none) []

/-- Whether the generated columns of the table have no loop ({name}`settledGenerated`). -/
def CatalogTable.generatedLoopFree (table : CatalogTable) : Bool :=
  (settledGenerated table.columns).length == (table.columns.filter (·.generated.isSome)).length

/-- The table with the expression of each generated column resolved over the scope, in
column order (issue path {lit}`[1, column, 2, item, 0]`); a loop is
{name}`RestrictionKind.generatedLoop`, which SQLite reports while CREATE TABLE runs. -/
def resolveGeneratedColumns (dqs : Bool) (scope : Scope) (table : CatalogTable)
    (definitions : List Syntax.ColumnDefinition) : Except ValueIssue CatalogTable := do
  let columns ← (table.columns.zip definitions).zipIdx.mapM fun ((column, definition), position) =>
    match column.generated, definition.generatedExpression with
    | some how, some (item, expression) =>
      (fun resolved => { column with generated := some { how with expression := resolved } }) <$>
        (resolveGeneratedExpression dqs scope expression).mapError (·.under [1, position, 2, item, 0])
    | some _, none | none, some _ | none, none => .ok column
  let resolved := { table with columns := columns ++ table.columns.drop definitions.length }
  if resolved.generatedLoopFree then .ok resolved else .error (.restriction [1] .generatedLoop)

/-! How the text of a definition spells the columns that it names. SQLite keeps the text of a table and of
an index, and prints a name of it as written when the text no longer resolves, for example after a
column was dropped ({lit}`error in table t after drop column: no such column: b`). The model keeps no text
for generated columns, table-level keys, foreign keys and indexes, so it records whether the text spelled
every column name as the column is declared ({lit}`CatalogTable.exactNames`,
{lit}`CatalogIndex.exactNames`). A name with a double quote is not exact, because SQLite adds a hint about
string literals to its error for such a name. -/

/-- Whether the column names of the table-level UNIQUE constraints and FOREIGN KEY constraints of a
definition are spelled as the columns are declared. A PRIMARY KEY constraint needs no spelling, because the
error of SQLite for a dropped key column prints the name of the statement. -/
def Syntax.TableConstraint.spelledAsDeclared (columns : List CatalogColumn) : Syntax.TableConstraint → Bool
  | .unique names _ | .foreignKey names .. =>
    names.all fun name => Belay.Sqlite.Model.spelledAsDeclared columns name .none
  | .primaryKey .. | .check .. | .deferral _ => true

/-- The table with the facts of its text set from the definition that created it:
{name}`CatalogTable.inlineUnique` holds the columns with a UNIQUE constraint, and
{name}`CatalogTable.exactNames` says that the table-level keys, the foreign keys and the generated
expressions spell every column as it is declared. -/
def CatalogTable.withSpelling (definitions : List Syntax.ColumnDefinition)
    (constraints : List Syntax.TableConstraint) (table : CatalogTable) : CatalogTable :=
  { table with
    inlineUnique := (definitions.zipIdx.filter fun (definition, _) =>
      definition.constraints.any Syntax.ColumnConstraint.isUnique).map (·.2)
    exactNames := constraints.all (·.spelledAsDeclared table.columns) &&
      definitions.all fun definition => match definition.generatedExpression with
        | some (_, expression) => expression.spelledAsDeclared table.columns
        | none => true }

/-! The key terms and the filter of CREATE INDEX (ADR 0014, D1). A term that is a column
name is a column key; any other term is an expression over the indexed table's row. The
prepare errors follow SQLite's {lit}`sqlite3CreateIndex` and {lit}`sqlite3ResolveSelfReference`,
checked natively with 3.51.0: the terms first, then the filter. -/

/-- The issue of a resolved key term or filter, or none: a {lit}`CURRENT_TIME`,
{lit}`CURRENT_DATE` or {lit}`CURRENT_TIMESTAMP` is SQLite's
{name}`ExprError.nondeterministicIndex` (with {lit}`filter` for the filter); a date and
time function, or a JSON function or another function that can fail
({name}`Resolved.Expr.isFallibleCall`), is a model restriction. -/
def indexExpressionIssue (filter : Bool) (resolved : Resolved.Expr) : Option ValueIssue :=
  if resolved.any Resolved.Expr.isNow then some (.prepare (.nondeterministicIndex filter))
  else if resolved.any Resolved.Expr.isDateCall then some (.restriction [] .indexDateFunction)
  else if resolved.any Resolved.Expr.isFallibleCall then some (.restriction [] .indexJsonFunction)
  else none

/-- A key term as an expression over the scope of the indexed table: a parameter is
{name}`ExprError.parameterInIndex` in SQLite's order ({name}`prohibitParameter`); a qualified name is
{name}`ExprError.qualifiedIndexTerm`; a call of a function that is not deterministic is
{name}`ExprError.nondeterministicIndex` where SQLite's walk finds no other error
({name}`prohibitNondeterministic`); else the resolved operand
({name}`resolveOperand`, with aggregates as misuse) and its
{name}`indexExpressionIssue`. -/
def indexExpressionTerm (dqs : Bool) (scope : Scope) (expression : Syntax.Expr) : Except ValueIssue KeyTerm :=
  prohibitParameter dqs scope (.parameterInIndex false) expression >>= fun _ =>
  if expression.hasQualifiedName then .error (.prepare .qualifiedIndexTerm) else do
    prohibitNondeterministic dqs scope (.nondeterministicIndex false) expression
    let (resolved, _) ← resolveOperand dqs scope {} true expression
    match indexExpressionIssue false resolved with
    | some issue => .error issue
    | none => .ok (.expression resolved)

/-- One key term of CREATE INDEX over the table's columns. An identifier that names a
column is that column; an unquoted {lit}`TRUE` or {lit}`FALSE` is an expression; a
double-quoted name that is no column, under the profile's {lit}`DQS_DDL`, and a string
literal are {name}`RestrictionKind.indexStringTerm`; any other name is
{lit}`no such column`, also {lit}`rowid`. {lit}`x COLLATE c` is the term of {lit}`x`, then
{lit}`no such collation sequence: c` for a name that names no collation, as
{lit}`sqlite3CreateIndex` checks a term's names before its collation. Every other term is
{name}`indexExpressionTerm`. -/
def indexTerm (dqs : Bool) (scope : Scope) (columns : List CatalogColumn) : Syntax.Expr → Except ValueIssue KeyTerm
  | expression@(.identifier name quote) =>
    match columnPosition columns name with
    | some position => .ok (.column position)
    | none =>
      if quote == .none && booleanKeywordName name then indexExpressionTerm dqs scope expression
      else if quote == .double && dqs then .error (.restriction [] .indexStringTerm)
      else .error (.prepare (.noSuchColumn name))
  | .string _ => .error (.restriction [] .indexStringTerm)
  | .collate operand name => do
    let term ← indexTerm dqs scope columns operand
    if (Collation.named? name).isNone then .error (.prepare (.noSuchCollation name)) else .ok term
  | expression@.null | expression@(.numeric _) | expression@(.blob _) | expression@(.parameter _)
  | expression@(.currentTime _)
  | expression@(.qualified ..) | expression@(.negate _) | expression@(.positive _) | expression@(.compare ..)
  | expression@(.and ..) | expression@(.or ..) | expression@(.not _) | expression@(.isNull ..)
  | expression@(.callStar _) | expression@(.call ..) | expression@(.arithmetic ..) | expression@(.cast ..)
  | expression@(.exists _) | expression@(.inQuery ..) | expression@(.subquery _) | expression@(.inList ..)
  | expression@(.between ..) | expression@(.caseOf ..) | expression@(.concatenate ..) | expression@(.raise ..) =>
    indexExpressionTerm dqs scope expression

/-- The key terms of CREATE INDEX in order, with their sort orders and collations: an
explicit {lit}`COLLATE`, else the column's, else {lit}`BINARY`
({name}`Syntax.Expr.collationIn`); the path of an issue of term {lit}`item` is
{lit}`[item, 0]` within the term list. A list with no term is SQLite's syntax error
({name}`ExprError.emptyKeyList`); SQL text cannot give it, so only syntax built in Lean does. -/
def indexKeys (dqs : Bool) (scope : Scope) (columns : List CatalogColumn) (terms : List Syntax.OrderTerm) :
    Except ValueIssue (List IndexKey) :=
  if terms.isEmpty then .error (.prepare .emptyKeyList) else terms.zipIdx.mapM fun (term, item) =>
    ((fun resolved => { term := resolved, descending := term.descending,
                        collation := term.expression.collationIn scope }) <$>
      indexTerm dqs scope columns term.expression).mapError (·.under [item, 0])

/-- The filter of a partial index as a condition over the scope of the indexed table, or
none: a parameter is {name}`ExprError.parameterInIndex` with {lit}`filter` in SQLite's order, aggregates are
misuse, a call of a function that is not deterministic is {name}`ExprError.nondeterministicIndex` with
{lit}`filter` ({name}`prohibitNondeterministic`), and the resolved condition has its {name}`indexExpressionIssue`. -/
def indexFilter (dqs : Bool) (scope : Scope) : Option Syntax.Expr → Except ValueIssue (Option Resolved.Expr)
  | none => .ok none
  | some term => do
    prohibitParameter dqs scope (.parameterInIndex true) term
    prohibitNondeterministic dqs scope (.nondeterministicIndex true) term
    let resolved ← condition [] (resolveOperand dqs scope {} true term)
    match indexExpressionIssue true resolved with
    | some issue => .error issue
    | none => .ok (some resolved)

/-! The CHECK constraints of CREATE TABLE and ADD COLUMN (ADR 0014, D2), resolved as
SQLite's {lit}`sqlite3EndTable` resolves them: after every other check of the definition,
in written order, as {lit}`WHERE` conditions over the table alone, with aggregates as
misuse and under the profile's {lit}`DQS_DDL`. Checked natively with 3.51.0. -/

/-- The CHECK constraints of one column definition, in written order; the path of an issue
of constraint {lit}`item` is {lit}`[2, item, 0]` within the definition. -/
def columnChecks (dqs : Bool) (scope : Scope) (definition : Syntax.ColumnDefinition) :
    Except ValueIssue (List CheckConstraint) :=
  definition.constraints.zipIdx.filterMapM fun (constraint, item) => match constraint with
    | .check condition label text => some <$> (resolveCheck dqs scope condition label text).mapError
      (·.under [2, item, 0])
    | .notNull _ | .primaryKey .. | .unique _ | .default .. | .collate _ | .references .. | .generated .. | .deferral _ => .ok none

/-- The table with the CHECK constraints of its definitions and of its table constraints
resolved over the scope, in written order: each column's in {name}`CatalogColumn.checks`
(issue path {lit}`[1, column, 2, item, 0]`), then the table constraints' in
{name}`CatalogTable.checks` (issue path {lit}`[2, item, 0]`). -/
def resolveTableChecks (dqs : Bool) (scope : Scope) (table : CatalogTable)
    (definitions : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint) :
    Except ValueIssue CatalogTable := do
  let checked ← (table.columns.zip definitions).zipIdx.mapM fun ((column, definition), position) =>
    (fun checks => { column with checks }) <$> (columnChecks dqs scope definition).mapError (·.under [1, position])
  let tableChecks ← constraints.zipIdx.filterMapM fun (constraint, item) => match constraint with
    | .check condition label text => some <$> (resolveCheck dqs scope condition label text).mapError
      (·.under [2, item, 0])
    | .primaryKey .. | .unique .. | .foreignKey .. | .deferral _ => .ok none
  .ok { table with columns := checked ++ table.columns.drop definitions.length, checks := tableChecks }

/-! Name resolution of CREATE TABLE and CREATE INDEX. ALTER TABLE ADD COLUMN follows its own
resolution path. The prepare checks follow the order of SQLite 3.51.0's
{lit}`sqlite3StartTable`, {lit}`sqlite3AddColumn`, {lit}`sqlite3AddPrimaryKey`,
{lit}`sqlite3EndTable` and {lit}`sqlite3CreateIndex`, because SQLite reports the first error it finds.
Model restrictions follow the prepare checks: a statement that SQLite refuses needs no model. -/

/-- Apply one column constraint of the last column of a table being created. -/
def applyConstraint (tableName : Identifier) (definition : Syntax.ColumnDefinition)
    (table : CatalogTable) : Syntax.ColumnConstraint → Except ExprError CatalogTable
  | .primaryKey descending algorithm autoIncrement =>
    if !table.primaryKey.isEmpty then .error (.multiplePrimaryKeys tableName) else
    if (table.columns.getLast?.bind (·.generated)).isSome then .error .generatedInPrimaryKey else
    let position := table.columns.length - 1
    let alias := if aliasesRowid (reportedType definition.declaredType) && !descending then some position else none
    setPrimaryKey table [position] alias descending algorithm autoIncrement
  | .default value sourceText =>
    if !constantDefault value then .error (.defaultNotConstant definition.name) else
    if (table.columns.getLast?.bind (·.generated)).isSome then .error .defaultOnGenerated else
    -- A default that the model does not describe leaves no default here; resolution then
    -- refuses the statement with {lit}`unmodeledDefault` ({lit}`modeledDefault`).
    .ok { table with columns := updateLast table.columns fun column =>
      { column with defaultValue := resolveColumnDefault column.affinity ⟨value, sourceText⟩ } }
  | .notNull algorithm => .ok { table with columns := updateLast table.columns fun column =>
      { column with notNull := true, notNullAlgorithm := algorithm.getD .abort } }
  | .unique algorithm => addUniqueKey table [table.columns.length - 1] algorithm
  | .collate name => match Collation.named? name with
    | none => .error (.noSuchCollation name)
    | some collation => .ok { table with columns := updateLast table.columns fun column => { column with collation, explicitCollation := true } }
  | .check .. => .ok table
  | .generated _ kind =>
    if (table.columns.getLast?.bind (·.generated)).isSome then .error (.errorInGenerated definition.name) else
    let stored := kind.any (·.isKeyword (bytes! "stored"))
    if kind.any (fun word => !word.isKeyword (bytes! "stored") && !word.isKeyword (bytes! "virtual")) then
      .error (.errorInGenerated definition.name) else
    if table.primaryKey.contains (table.columns.length - 1) then .error .generatedInPrimaryKey else
    if definition.constraints.any (· matches .default ..) &&
        (table.columns.getLast?.bind (·.defaultValue)).isSome then .error (.errorInGenerated definition.name) else
    -- The expression resolves over the whole table in {lit}`resolveGeneratedColumns`.
    .ok { table with columns := updateLast table.columns fun column =>
      { column with generated := some { expression := .literal .null, stored } } }
  | .references referenced columns onDelete onUpdate =>
    if columns.length > 1 then .error (.foreignKeyOneColumn definition.name referenced) else
    let key : ForeignKey := { table := referenced, columns := [table.columns.length - 1], referenced := columns,
                              onDelete, onUpdate }
    .ok { table with columns := updateLast table.columns fun column =>
      { column with foreignKeys := column.foreignKeys ++ [key] } }
  | .deferral deferred => .ok (table.deferLast deferred)

/-- Add the column definitions in written order: {lit}`too many columns on %s` when
a column would exceed the limit, then {lit}`duplicate column name: %s`, then each
column constraint ({lit}`sqlite3AddColumn` and the constraint actions). Each column has the
strict type of the table's {name}`CatalogTable.strict` ({name}`definedColumn`). -/
def addDefinitions (limit : Nat) (tableName : Identifier) (table : CatalogTable) :
    List Syntax.ColumnDefinition → Except ExprError CatalogTable
  | [] => .ok table
  | definition :: rest => do
    if table.columns.length + 1 > limit then throw (.tooManyColumns tableName)
    if (columnPosition table.columns definition.name).isSome then
      throw (.duplicateColumn definition.name)
    let added := { table with columns := table.columns ++ [definedColumn table.strict definition] }
    let constrained ← definition.constraints.foldlM (applyConstraint tableName definition) added
    addDefinitions limit tableName constrained rest

/-- Apply the table constraints in written order. A table PRIMARY KEY with one
column of declared type INTEGER is a rowid alias, whatever its sort order. A CHECK waits
for {name}`resolveTableChecks`. A {lit}`FOREIGN KEY` adds a {name}`ForeignKey` after SQLite's
checks: the number of referenced columns, then each column; its deferral clause sets whether it
is deferred ({name}`CatalogTable.deferLast`). -/
def addTableConstraints (tableName : Identifier) (table : CatalogTable) :
    List Syntax.TableConstraint → Except ExprError CatalogTable
  | [] => .ok table
  | .primaryKey [] _ _ :: _ | .unique [] _ :: _ => throw .emptyKeyList
  | .primaryKey names algorithm autoIncrement :: rest => do
    if !table.primaryKey.isEmpty then throw (.multiplePrimaryKeys tableName)
    let positions ← keyPositions table.columns names
    if positions.any fun position => (table.columns[position]?.bind (·.generated)).isSome then
      throw .generatedInPrimaryKey
    let alias := match positions with
      | [position] => if aliasesRowid (table.columns[position]?.bind (·.declaredType)) then some position else none
      | _ => none
    let keyed ← setPrimaryKey table positions alias table.primaryKeyDescending algorithm autoIncrement
    addTableConstraints tableName keyed rest
  | .unique names algorithm :: rest => do
    let positions ← keyPositions table.columns names
    let keyed ← addUniqueKey table positions algorithm
    addTableConstraints tableName keyed rest
  | .check .. :: rest => addTableConstraints tableName table rest
  | .foreignKey columns target referenced onDelete onUpdate :: rest => do
    if !referenced.isEmpty && referenced.length != columns.length then throw .foreignKeyColumnCount
    let positions ← columns.mapM fun name => match columnPosition table.columns name with
      | some position => .ok position
      | none => .error (.unknownForeignKeyColumn name)
    let key : ForeignKey := { table := target, columns := positions, referenced, onDelete, onUpdate }
    addTableConstraints tableName { table with foreignKeys := table.foreignKeys ++ [key] } rest
  | .deferral deferred :: rest => addTableConstraints tableName (table.deferLast deferred) rest

/-- The table scope for a generated column has no hidden rowid.
Validate a database qualifier against the destination of CREATE or ALTER. -/
def generatedScope (name : Identifier) (columns : List CatalogColumn) (owner : Identifier) : Scope :=
  [{ name, columns, hasRowid := false, schemaName := owner }]

/-- Resolve CREATE TABLE, of a catalog description or in a script. Path 1 is the column list
and path 2 the table constraints. A {lit}`WITHOUT ROWID` table
({name}`CatalogTable.asWithoutRowid`) without a primary key is SQLite's
{lit}`PRIMARY KEY missing on table %s`, after the errors of its definitions and of a
{lit}`STRICT` table's types ({name}`strictTypeError`), whose key columns are NOT NULL
({name}`CatalogTable.withStrictKeys`); then the CHECK
constraints resolve under the profile's {lit}`DQS_DDL`. AUTOINCREMENT needs a rowid alias
and space for the two columns of the implicit sequence table. An existing view gives {name}`PrepareError.viewExists`. -/
def resolveCreateTable (context : ResolveContext) (catalog : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition)
    (constraints : List Syntax.TableConstraint) (options : Syntax.TableOptions := {})
    (owner : Identifier := Schemas.mainName) : StatementResolution :=
  let statistics := context.mode == .description && statisticsTable name columns constraints
  if reservedName name && !statistics then
    if context.mode == .description then restrict [0] .engineTable
    else prepareError catalog (.expression (.reservedName name))
  else match catalog.find name with
  | some (_, { entry := .table _, .. }) => prepareError catalog (.tableExists name)
  | some (_, { entry := .view _, .. }) => prepareError catalog (.viewExists name)
  | some (_, { entry := .index _, .. }) => prepareError catalog (.indexNameUsed name)
  | some (_, { entry := .trigger _, .. }) | none =>
    match addDefinitions context.profile.limits.columns name { columns := [], strict := options.strict } columns >>=
        (addTableConstraints name · constraints) with
    | .error error => prepareError catalog (.expression error)
    | .ok table =>
      if table.autoIncrement && table.rowidAlias.isNone then prepareError catalog (.expression .autoIncrementKey)
      else if table.autoIncrement && options.withoutRowid then prepareError catalog (.expression .autoIncrementWithoutRowid)
      else match strictTypeError name table with
      | some error => prepareError catalog (.expression error)
      | none =>
      let table := if options.withoutRowid then table.asWithoutRowid else table.withStrictKeys
      if options.withoutRowid && table.primaryKey.isEmpty then
        prepareError catalog (.expression (.primaryKeyMissing name))
      else if table.columns.all (·.generated.isSome) then prepareError catalog (.expression .onlyGeneratedColumns)
      else match resolveTableChecks context.profile.dqsDdl (Scope.single name table.columns !table.withoutRowid)
          table columns constraints with
      | .error issue => issueResolution catalog [] issue
      | .ok table =>
      match resolveGeneratedColumns context.profile.dqsDdl (generatedScope name table.columns owner) table columns with
      | .error issue => issueResolution catalog [] issue
      | .ok table =>
        if columns.any (rowidName ·.name) then restrict [1] .rowidColumnName
        else if columns.any (!·.constraints.all Syntax.ColumnConstraint.modeledDefault) then
          restrict [1] .unmodeledDefault
        else if !table.autoKeySupported then prepareError catalog (.expression .autoIncrementKey)
        else if table.autoIncrement && !Catalog.sequenceTable.supported context.profile.limits then restrict [1] .engineTable
        else .ok (.createTable catalog.length name (table.withSpelling columns constraints),
          catalog.createTableWithSequence name (table.withSpelling columns constraints))

/-- Resolve CREATE INDEX, of a catalog description or in a script, in SQLite's order: the
table, its reserved name, the index name, the name in use, the key terms
({name}`indexKeys`, path 3) and the filter ({name}`indexFilter`, path 4), both over the
table alone and under the profile's {lit}`DQS_DDL`. A CREATE INDEX that runs builds the
index over the existing rows in execution. A view target is {name}`PrepareError.viewNotIndexed`, without a look at the view's query or at
the other names. -/
def resolveCreateIndex (context : ResolveContext) (catalog : Catalog)
    (name : Identifier) (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm)
    (filter : Option Syntax.Expr) : StatementResolution :=
  match catalog.findTable tableName with
  | none => if (catalog.findView tableName).isSome then prepareError catalog .viewNotIndexed
      else prepareError catalog (.noSuchTable tableName)
  | some (position, table) =>
    if reservedName tableName then prepareError catalog (.expression (.tableMayNotBeIndexed tableName))
    else if reservedName name then prepareError catalog (.expression (.reservedName name))
    else match catalog.find name with
    | some (_, { entry := .table _, .. }) | some (_, { entry := .view _, .. }) =>
      prepareError catalog (.tableNameUsed name)
    | some (_, { entry := .index _, .. }) => prepareError catalog (.indexExists name)
    | some (_, { entry := .trigger _, .. }) | none =>
      let scope := Scope.single tableName table.columns !table.withoutRowid
      let dqs := context.profile.dqsDdl
      match indexKeys dqs scope table.columns terms with
      | .error issue => issueResolution catalog [3] issue
      | .ok keys => match indexFilter dqs scope filter with
        | .error issue => issueResolution catalog [4] issue
        | .ok resolvedFilter =>
          let created := { table := position, keys, unique, filter := resolvedFilter,
                              exactNames := indexSpelledAsDeclared table.columns terms filter }
          .ok (.createIndex catalog.length name created, catalog.createIndex name created)

/-! Whether a query names a schema in one of its sources (ADR 0017, S6). Only a two-state query may
read {lit}`before.t`, so a stored view body and a trigger refuse it and a plain query ignores the
initial database. -/

/-- Whether a query has a source with a schema name, as {lit}`before.t` has: the first source or
a joined source. -/
def Syntax.Subquery.hasSchemaSource (query : Syntax.Subquery) : Bool :=
  query.source.any (·.schema.isSome) || query.joins.any (·.source.schema.isSome)

/-! CREATE VIEW retains unresolved syntax. SQLite checks parameters and the object
name now; referenced objects and output-column counts are checked when the view is used. -/

/-- The first reference that would escape a persistent view's owning
database. Check even unused subqueries before storing the definition. -/
def CatalogView.foreignSource (view : CatalogView) (owner : Identifier) : Option Identifier :=
  (view.query :: view.subqueries).findSome? fun query =>
    (query.source.toList ++ query.joins.map (·.source)).findSome? fun source =>
      source.schema.filter fun schema => !schema.sameName owner

/-- Resolve CREATE VIEW. Parameters and references outside a persistent
owner fail at creation. TEMP views bind sources when read. A local
single-image definition cannot capture the initial observation. -/
def resolveCreateView (catalog : Catalog) (name : Identifier) (ifNotExists : Bool)
    (view : CatalogView) (owner : Option Identifier := none) : StatementResolution :=
  if view.query.hasParameter || view.subqueries.any Syntax.Subquery.hasParameter then
    prepareError catalog .viewVariables
  else if owner.isNone && (view.query.hasSchemaSource || view.subqueries.any Syntax.Subquery.hasSchemaSource) then
    restrict [] .initialDatabase
  else if let some bad := owner.bind (fun slot =>
      if slot.sameName Schemas.tempName then none else view.foreignSource slot) then
    prepareError catalog (.foreignSchema true name bad)
  else if reservedName name then prepareError catalog (.expression (.reservedName name))
  else match catalog.find name with
  | some (_, { entry := .table _, .. }) =>
    if ifNotExists then .ok (.drop [], catalog.drop []) else prepareError catalog (.tableExists name)
  | some (_, { entry := .view _, .. }) =>
    if ifNotExists then .ok (.drop [], catalog.drop []) else prepareError catalog (.viewExists name)
  | some (_, { entry := .index _, .. }) => prepareError catalog (.indexNameUsed name)
  | some (_, { entry := .trigger _, .. }) => prepareError catalog (.tableExists name)
  | none => .ok (.createView catalog.length name view, catalog.createView name view)

end Belay.Sqlite.Model
