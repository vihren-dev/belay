module

public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Ddl.RenameEdits
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
import Belay.Sqlite.Model.Resolution.Ddl.Drops
import Belay.Sqlite.Model.Resolution.Ddl.RenameDispatch
import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions

public section

set_option doc.verso true

/-! ALTER TABLE checks for the NULL keyword before accepting an added column. -/

namespace Belay.Sqlite.Model

/-- Whether an expression is the keyword {lit}`NULL`. It lists every constructor, so a new
expression form needs a decision here. -/
def isNullKeyword : Syntax.Expr → Bool
  | .null => true
  | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier .. | .qualified ..
  | .negate _ | .positive _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _
  | .call .. | .arithmetic .. | .cast .. | .collate .. | .exists _ | .inQuery .. | .subquery _
  | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. => false

/-! Name resolution of ALTER TABLE ADD COLUMN. The prepare checks follow the order of
SQLite 3.51.0's {lit}`sqlite3AlterBeginAddColumn`, {lit}`sqlite3AddColumn`, the constraint
actions and {lit}`sqlite3AlterFinishAddColumn`, because SQLite reports the first error it
finds. Model restrictions follow the prepare checks. -/

/-- SQLite's old-row conversion can look through a cast or sign to find a
literal. The model excludes these expressions from ADD COLUMN until it can
reproduce their readback. Resolution gives {lit}`add-column-constraint`. Signed numeric literals already have a {name}`DefaultForm.literal`. -/
private def addedDefault (affinity : Affinity) (written : Syntax.DefaultExpression) :
    Option ColumnDefault := do
  let d ← resolveColumnDefault affinity written
  if let .expression _ := d.form then
    match written.expression with
    | .cast .. | .positive _ | .negate _ => return ← none
    | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .identifier ..
    | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
    | .qualified .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList ..
    | .between .. | .caseOf .. | .concatenate .. | .raise .. => pure ()
  return d

/-- Construct added-column metadata after PRIMARY KEY and UNIQUE have been
rejected. NOT NULL sets nullability and its {lit}`ON CONFLICT` algorithm (ABORT without
one), as in CREATE TABLE, and each written DEFAULT replaces the preceding default, as in
SQLite, resolved once ({name}`resolveColumnDefault`) with the affinity of the column, which
has the strict type of a {lit}`STRICT` table ({name}`definedColumn`). A DEFAULT that the model does not
describe gives {lean}`(none : Option CatalogColumn)`. Key constraints leave this metadata
unchanged; callers must reject them before using this helper. -/
def addedColumn (strict : Bool) (definition : Syntax.ColumnDefinition) : Option CatalogColumn :=
  definition.constraints.foldlM (fun column constraint => match constraint with
    | .notNull algorithm => some { column with notNull := true, notNullAlgorithm := algorithm.getD .abort }
    | .default expression sourceText =>
      (addedDefault column.affinity ⟨expression, sourceText⟩).map fun resolved =>
        { column with defaultValue := some resolved }
    | .collate name => (Collation.named? name).map fun collation => { column with collation, explicitCollation := true }
    | .primaryKey .. | .unique _ | .check .. | .references .. | .generated .. | .deferral _ => some column)
    (definedColumn strict definition)

/-- The model restriction of an added column that SQLite checks only while ADD COLUMN runs, or
none. A deferral clause
before the column's first {lit}`REFERENCES` is {name}`RestrictionKind.addColumnConstraint`,
because SQLite applies it to a key of another column, and a column of a
{lit}`STRICT` table without a type that it admits ({name}`StrictType.ofReported`) is
{name}`RestrictionKind.addColumnStrictType`, as is a default that does not fit the type
({lit}`strictDefaultFits`, after the column is built). -/
def addColumnRestriction (table : CatalogTable) (definition : Syntax.ColumnDefinition) : Option RestrictionKind :=
  if (definition.constraints.takeWhile (!· matches .references ..)).any (· matches .deferral _) then
    some .addColumnConstraint
  else if table.strict && (StrictType.ofReported (reportedType definition.declaredType)).isNone then
    some .addColumnStrictType
  else none

/-- Whether the default of an added column fits its strict type ({name}`StrictType.fits`): a
column without a strict type, or with a time default, fits. SQLite checks the default of a
{lit}`STRICT` table's column only while ADD COLUMN runs, as {lit}`type mismatch on DEFAULT`
when the table has rows (checked natively with 3.51.0). -/
def strictDefaultFits (column : CatalogColumn) : Bool :=
  match column.strictType, readDefaultValue column with
  | some strictType, .ok value => strictType.fits value
  | some _, .error _ | none, _ => true

/-- Whether SQLite treats the written default of an added column as no default for the
{lit}`REFERENCES` check of {lit}`sqlite3AlterFinishAddColumn`: no DEFAULT is written, or the
last written DEFAULT (each replaces the preceding one) is the literal {lit}`NULL`, also with
the unary plus that the grammar admits before a bare term ({lit}`DEFAULT +NULL`). The check reads
this syntax, not the value: {lit}`-NULL`, a cast or any other expression that evaluates to NULL
is a non-NULL default. {lit}`DEFAULT (NULL)` has the same syntax tree as
{lit}`DEFAULT NULL`. The model has no column
default value for a signed NULL, so a signed NULL default is unsupported anyway; the unary plus
case only keeps this function equal to SQLite's rule. For example, the column
{lit}`c DEFAULT NULL` gives
{lean}`literalNullDefault { name := Identifier.ofString "c", declaredType := none, constraints := [.default .null "NULL"] }`. -/
def literalNullDefault (definition : Syntax.ColumnDefinition) : Bool :=
  let written : Option Syntax.Expr := definition.constraints.reverse.findSome? fun constraint =>
    match constraint with
    | .default expression _ => some expression
    | .notNull _ | .primaryKey .. | .unique _ | .collate _ | .check .. | .references .. | .generated .. | .deferral _ => none
  match written with
  | none | some .null => true
  | some (.positive operand) => isNullKeyword operand
  | some (.numeric _) | some (.string _) | some (.blob _) | some (.parameter _) | some (.currentTime _)
  | some (.identifier ..) | some (.qualified ..) | some (.negate _) | some (.compare ..) | some (.and ..)
  | some (.or ..) | some (.not _) | some (.isNull ..) | some (.callStar _) | some (.call ..)
  | some (.arithmetic ..) | some (.cast ..) | some (.collate ..) | some (.exists _) | some (.inQuery ..)
  | some (.subquery _) | some (.inList ..) | some (.between ..) | some (.caseOf ..)
  | some (.concatenate ..) | some (.raise ..) => false

/-- The foreign keys of a column added at the position, from its constraints in written order:
each {lit}`REFERENCES` adds one, and a deferral clause sets whether the last of them so far is
deferred. -/
def addedForeignKeys (position : Nat) (constraints : List Syntax.ColumnConstraint) : List ForeignKey :=
  constraints.foldl (fun keys constraint => match constraint with
    | .references target columns onDelete onUpdate =>
      keys ++ [{ table := target, columns := [position], referenced := columns, onDelete, onUpdate }]
    | .deferral deferred => updateLast keys fun key => { key with deferred }
    | .notNull _ | .primaryKey .. | .unique _ | .default .. | .collate _ | .check .. | .generated .. => keys) []

/-- Use CREATE TABLE's constraint actions in written order to validate a generated definition
and recover its storage mode. Ordinary columns keep the ADD-specific default conversion. -/
def addedGeneration (name : Identifier) (table : CatalogTable) (definition : Syntax.ColumnDefinition) :
    Except ExprError (Option (Nat × Syntax.Expr × GeneratedColumn)) :=
  match definition.generatedExpression with
  | none => .ok none
  | some (item, expression) => do
    let added := {table with columns := table.columns ++ [definedColumn table.strict definition]}
    let result ← definition.constraints.foldlM (applyConstraint name definition) added
    let some how := result.columns.getLast?.bind (·.generated) | throw (.errorInGenerated definition.name)
    return some (item, expression, how)

/-- An added expression sees every declared column, including itself, and no hidden rowid.
Resolve it with the same rules as CREATE and check the whole dependency graph. -/
def resolveAddedGeneration (dqs : Bool) (name : Identifier) (table : CatalogTable)
    (column : CatalogColumn) (generation : Option (Nat × Syntax.Expr × GeneratedColumn))
    (owner : Identifier := Schemas.mainName) :
    Except ValueIssue (Option GeneratedColumn) :=
  match generation with
  | some (item, expression, how) => do
    let scope := generatedScope name (table.columns ++ [column]) owner
    let resolved ← (resolveGeneratedExpression dqs scope expression).mapError (·.under [1, 2, item, 0])
    let generated := some {how with expression := resolved}
    let extended := {table with columns := table.columns ++ [{column with generated}]}
    if extended.generatedLoopFree then return generated else throw (.restriction [1] .generatedLoop)
  | none => .ok none

/-- Report the schema recheck under the catalog spelling. SQLite tests a STORED
addition for existing rows before rendering this diagnostic. -/
def addedExpressionError (catalog : Catalog) (position : Nat) (tableName : Identifier)
    (generation : Option (Nat × Syntax.Expr × GeneratedColumn)) (column : CatalogColumn)
    (checks : List CheckConstraint) (error : ExprError) : PrepareError :=
  let name := (catalog[position]?.map (·.name)).getD tableName
  let quickCheck := !checks.isEmpty || column.strictType.isSome || column.notNull
  .dependentObject .table name (.afterAddColumn (generation.any (·.2.2.stored)) quickCheck) (.expression error)

/-- Resolve ALTER TABLE ADD COLUMN. Path 1 is the column definition. Its CHECK constraints
resolve over the table with the new column ({name}`columnChecks`); one that SQLite cannot
resolve is {name}`RestrictionKind.addColumnCheckError`, as SQLite reports it while the
statement runs. A default that does not fit the column's strict type
({name}`strictDefaultFits`) is {name}`RestrictionKind.addColumnStrictType`. Its
{lit}`REFERENCES` constraints are its foreign keys, and a deferral clause sets whether the last
of them so far is deferred. A view target is {name}`PrepareError.viewAddColumn`, without a look at the view's query. -/
def resolveAddColumn (context : ResolveContext) (catalog : Catalog) (enforced : Bool)
    (tableName : Identifier) (definition : Syntax.ColumnDefinition)
    (owner : Identifier := Schemas.mainName) : StatementResolution :=
  match catalog.findTable tableName with
  | none => if (catalog.findView tableName).isSome then prepareError catalog .viewAddColumn
      else prepareError catalog (.noSuchTable tableName)
  | some (position, table) =>
    if reservedName tableName then prepareError catalog (.expression (.tableMayNotBeAltered tableName))
    else if table.columns.length + 1 > context.profile.limits.columns then
      prepareError catalog (.expression (.tooManyColumns tableName))
    else if (columnPosition table.columns definition.name).isSome then
      prepareError catalog (.expression (.duplicateColumn definition.name))
    else if let some error := definition.constraints.findSome? (·.parseError definition.name) then
      prepareError catalog (.expression error)
    else match addedGeneration tableName table definition with
    | .error error => prepareError catalog (.expression error)
    | .ok generation =>
    if definition.constraints.any Syntax.ColumnConstraint.isPrimaryKey && !table.primaryKey.isEmpty then
      prepareError catalog (.expression (.multiplePrimaryKeys tableName))
    else if definition.constraints.any Syntax.ColumnConstraint.nonconstantDefault then
      prepareError catalog (.expression (.defaultNotConstant definition.name))
    else if definition.constraints.any Syntax.ColumnConstraint.isPrimaryKey then prepareError catalog (.expression .cannotAddPrimaryKey)
    else if definition.constraints.any Syntax.ColumnConstraint.isUnique then prepareError catalog (.expression .cannotAddUnique)
    else if rowidName definition.name then restrict [1] .rowidColumnName
    else match addColumnRestriction table definition with
    | some kind => restrict [1] kind
    | none =>
      match addedColumn table.strict definition with
      | none => restrict [1] .addColumnConstraint
      | some column =>
        if !strictDefaultFits column then restrict [1] .addColumnStrictType else
        let scope := Scope.single tableName (table.columns ++ [column]) !table.withoutRowid
        match columnChecks context.profile.dqsDdl scope definition with
        | .error (.prepare _) => restrict [1] .addColumnCheckError
        | .error (.restriction path reason) => restrict (1 :: path) reason
        | .ok checks =>
          match resolveAddedGeneration context.profile.dqsDdl tableName table column generation owner with
          | .error (.prepare error) =>
            prepareError catalog (addedExpressionError catalog position tableName generation column checks error)
          | .error (.restriction path reason) => restrict path reason
          | .ok generated =>
          let column := { column with checks, generated, foreignKeys := addedForeignKeys table.columns.length definition.constraints }
          .ok (.addColumn position column (enforced && !column.foreignKeys.isEmpty && !literalNullDefault definition),
            catalog.addColumn position column)

/-! The keys of a table and of its indexes after ALTER TABLE DROP COLUMN: every column position moves as
{lit}`dropPosition` says. -/

/-- The key term with its column position changed for the drop of the column at {lit}`index`. -/
def KeyTerm.dropColumn (index : Nat) : KeyTerm → KeyTerm
  | .column position => .column (dropPosition index position)
  | .expression value => .expression (value.dropColumn index)

/-- The index key with its term changed for the drop of the column at {lit}`index`. -/
def IndexKey.dropColumn (index : Nat) (key : IndexKey) : IndexKey :=
  { key with term := key.term.dropColumn index }

/-- The unique key with its terms and its filter changed for the drop of the column at {lit}`index`. -/
def UniqueKey.dropColumn (index : Nat) (key : UniqueKey) : UniqueKey :=
  { terms := key.terms.map (·.dropColumn index), filter := key.filter.map (·.dropColumn index) }

/-- The index with its terms and its filter changed for the drop of the column at {lit}`index` of the
table at the catalog position {lit}`table`; an index of another table stays. -/
def CatalogIndex.dropColumn (table index : Nat) (definition : CatalogIndex) : CatalogIndex :=
  if definition.table = table then
    { definition with keys := definition.keys.map (·.dropColumn index),
                      filter := definition.filter.map (·.dropColumn index) }
  else definition

/-- Whether the term reads the column at {lit}`index`. -/
def KeyTerm.readsColumn (index : Nat) : KeyTerm → Bool
  | .column position => position == index
  | .expression value => value.readsColumn index

/-- Whether an index of the table at the catalog position {lit}`table` reads the column at {lit}`index` in
a key term or in its filter. An index of another table does not. -/
def CatalogIndex.readsColumn (table index : Nat) (definition : CatalogIndex) : Bool :=
  definition.table == table &&
    (definition.keys.any (·.term.readsColumn index) || (definition.filter.map (·.readsColumn index)).getD false)

/-- Whether a key reads the column at {lit}`index` in a term or in its filter. -/
def UniqueKey.readsColumn (index : Nat) (key : UniqueKey) : Bool :=
  key.terms.any (·.term.readsColumn index) || (key.filter.map (·.readsColumn index)).getD false

/-! The CHECK constraints that remain after a column drop. -/

/-- The CHECK constraints of the table that stay when the column at the index is dropped: those of the
other columns in column order, then those of the table constraints. -/
def CatalogTable.checksAfterDrop (index : Nat) (table : CatalogTable) : List CheckConstraint :=
  (table.columns.eraseIdx index).flatMap (·.checks) ++ table.checks

/-! The catalog table after ALTER TABLE DROP COLUMN (ADR 0019, D4): the column is gone, with its own
CHECK constraints, generated expression and column-level foreign keys, and every position that the table
keeps moves as {lit}`dropPosition` says. The table keeps the order of its other columns and the
algorithms of its keys. -/

/-- The name token of a CHECK text with its target changed for the drop of the column at {lit}`index`. -/
def LabelName.dropColumn (index : Nat) (name : LabelName) : LabelName :=
  match name.target with
  | .table => name
  | .column position => { name with target := .column (dropPosition index position) }

/-- The CHECK constraint with its condition and the targets of the tokens of its text changed for the
drop of the column at {lit}`index`. -/
def CheckConstraint.dropColumn (index : Nat) (check : CheckConstraint) : CheckConstraint :=
  { check with condition := check.condition.dropColumn index,
               source := check.source.map fun text => { text with names := text.names.map (·.dropColumn index) } }

/-- The foreign key with the positions of its child columns changed for the drop of the column at
{lit}`index`. -/
def ForeignKey.dropColumn (index : Nat) (key : ForeignKey) : ForeignKey :=
  { key with columns := key.columns.map (dropPosition index) }

/-- The column with the positions in its CHECK constraints, generated expression and foreign keys changed
for the drop of the column at {lit}`index`. -/
def CatalogColumn.dropColumn (index : Nat) (column : CatalogColumn) : CatalogColumn :=
  { column with checks := column.checks.map (·.dropColumn index),
                foreignKeys := column.foreignKeys.map (·.dropColumn index),
                generated := column.generated.map fun how => { how with expression := how.expression.dropColumn index } }

/-- The table without the column at {lit}`index`, with every position that the table keeps changed
({lit}`dropPosition`): the other columns, the primary key, the rowid alias, the UNIQUE keys, the CHECK
constraints and the foreign keys of the table constraints. -/
def CatalogTable.dropColumnAt (index : Nat) (table : CatalogTable) : CatalogTable :=
  { table with
    columns := (table.columns.eraseIdx index).map (·.dropColumn index)
    primaryKey := table.primaryKey.map (dropPosition index)
    rowidAlias := table.rowidAlias.map (dropPosition index)
    uniqueKeys := table.uniqueKeys.map (·.map (dropPosition index))
    checks := table.checks.map (·.dropColumn index)
    foreignKeys := table.foreignKeys.map (·.dropColumn index)
    inlineUnique := table.inlineUnique.map (dropPosition index) }

/-! The catalog after ALTER TABLE DROP COLUMN, and when a drop is one that the model runs on rows
(ADR 0019, D4). {lit}`Catalog.dropColumn` changes only the table and its indexes. A view or a trigger is
syntax that is resolved at each use, so the resolver decides whether it still resolves and stores the
definitions that SQLite writes ({lit}`Resolved.Statement.dropColumn`). {lit}`Catalog.droppable` lists what
the model needs of the other objects, so that no expression keeps a place of the dropped cells. -/

/-- Whether no CHECK constraint, generated expression or foreign key of the table depends on the column at
{lit}`index`, apart from those of that column, which go with it. A CHECK constraint or generated
expression depends on a column that it reads, and a foreign key on a child column that it names. -/
def CatalogTable.independentOf (index : Nat) (table : CatalogTable) : Bool :=
  (table.columns.eraseIdx index).all (fun column =>
      column.checks.all (!·.condition.readsColumn index) &&
        (column.generated.map (!·.expression.readsColumn index)).getD true &&
        column.foreignKeys.all (!·.columns.contains index)) &&
    table.checks.all (!·.condition.readsColumn index) && table.foreignKeys.all (!·.columns.contains index)

/-- Whether the column at {lit}`index` can leave the table: it is not the only column, it is no part of
the primary key or of a UNIQUE key, and nothing in the table depends on it ({name}`CatalogTable.independentOf`). -/
def CatalogTable.droppable (index : Nat) (table : CatalogTable) : Bool :=
  decide (index < table.columns.length) && decide (2 ≤ table.columns.length) && !table.primaryKey.contains index &&
    table.rowidAlias != some index && !table.uniqueKeys.any (·.contains index) && table.independentOf index

/-- The object at a catalog slot after the drop of the column at {lit}`index` of the table at the catalog
position: that table without the column ({lit}`CatalogTable.dropColumnAt`), an index with its positions
changed ({lit}`CatalogIndex.dropColumn`), and every other object as it is. -/
def CatalogObject.dropColumn (position index slot : Nat) (object : CatalogObject) : CatalogObject :=
  match object.entry with
  | .table table => if slot = position then { object with entry := .table (table.dropColumnAt index) } else object
  | .index definition => { object with entry := .index (definition.dropColumn position index) }
  | .view _ | .trigger _ => object

/-- The catalog after the drop of the column at {lit}`index` of the table at the catalog position: that
table without the column and the indexes with their positions changed ({name}`CatalogObject.dropColumn`).
Every other object stays. -/
def Catalog.dropColumn (catalog : Catalog) (position index : Nat) : Catalog :=
  catalog.mapIdx (CatalogObject.dropColumn position index)

/-- Move parent positions in a selected index after a column is removed. Rowids survive unchanged. -/
def ParentKey.dropColumn (index : Nat) : ParentKey → ParentKey
  | .rowid => .rowid
  | .columns pairs => .columns (pairs.map fun pair => (pair.1, dropPosition index pair.2))

/-- The expected selection before moving any child positions, including for self references. -/
def ParentLink.dropColumn (position index : Nat) : ParentLink → ParentLink
  | .located slot parent => .located slot (if slot = position then parent.dropColumn index else parent)
  | .missing => .missing
  | .mismatch slot => .mismatch slot

/-- True unless a selected column key at the altered position has a pair reading the
removed column. This keeps every parent comparison away from the deleted cell. -/
def ParentLink.avoidsColumn (position index : Nat) : ParentLink → Bool
  | .located slot (.columns pairs) => slot != position || pairs.all (·.2 != index)
  | .located _ .rowid | .missing | .mismatch _ => true

/-- SQLite forbids an index reading the dropped column. For incoming references the model
also requires that the original selection avoids the column and that selecting again yields
the old link with parent positions adjusted. Missing and mismatched links stay unresolved.
Failure of either model check gives {Lean.Doc.name}`RestrictionKind.alterDrop`. -/
def CatalogObject.allowsDrop (before after : Catalog) (name : Identifier) (position index : Nat)
    (object : CatalogObject) : Bool :=
  match object.entry with
  | .index definition => !definition.readsColumn position index
  | .table other => other.allForeignKeys.all fun key =>
      !key.table.sameName name ||
        let old := before.parentLink key
        old.avoidsColumn position index && decide (after.parentLink key = old.dropColumn position index)
  | .view _ | .trigger _ => true

/-- Whether the column at {lit}`index` of the table at the catalog position can be dropped by the model: the
table allows it ({name}`CatalogTable.droppable`) and every object of the catalog allows it
({name}`CatalogObject.allowsDrop`). A position that is no table cannot. -/
def Catalog.droppable (catalog : Catalog) (position index : Nat) : Bool :=
  match catalog[position]? with
  | some { name, entry := .table table } => table.droppable index &&
    catalog.all (·.allowsDrop catalog (catalog.dropColumn position index) name position index)
  | some { entry := .index _, .. } | some { entry := .view _, .. } | some { entry := .trigger _, .. } => false
  | none => false

/-! The objects that make SQLite refuse ALTER TABLE DROP COLUMN after it edited the table text (ADR 0019,
D4). SQLite parses every stored definition again with the column gone ({lit}`renameTestSchema` with the words
{lit}`after drop column`) and reports the first definition that fails, in schema order. A table fails when a key,
a CHECK constraint, a generated expression or a foreign key still names the column; an index fails when it reads
it; a view or a trigger fails when its text no longer resolves. The message prints the name as the text spells it,
so the model gives an error only where it knows the spelling, and restricts the statement otherwise. -/

/-- What a table still holds that names a column that leaves it. -/
inductive TableDependency where
  /-- A table-level UNIQUE key. -/
  | keys
  /-- A CHECK constraint of another column or of the table. -/
  | checks
  /-- A generated column. -/
  | generated
  /-- A foreign key of another column or of the table. -/
  | foreign
  /-- No column that stays is a non-generated column. -/
  | onlyGenerated
  deriving Repr, DecidableEq

/-- Whether a generated expression of a column other than the one at {lit}`index` reads that column. -/
def CatalogTable.generatedReads (index : Nat) (table : CatalogTable) : Bool :=
  (table.columns.eraseIdx index).any fun column =>
    (column.generated.map (·.expression.readsColumn index)).getD false

/-- Whether a foreign key that stays names the column at {lit}`index` in its child columns. -/
def CatalogTable.foreignNames (index : Nat) (table : CatalogTable) : Bool :=
  (table.columns.eraseIdx index).any (fun column => column.foreignKeys.any (·.columns.contains index)) ||
    table.foreignKeys.any (·.columns.contains index)

/-- Whether every column that stays when the column at {lit}`index` leaves is a generated column. -/
def CatalogTable.leavesOnlyGenerated (index : Nat) (table : CatalogTable) : Bool :=
  (table.columns.eraseIdx index).all (·.generated.isSome)

/-- The kinds of failure of the table after the drop of the column at {lit}`index`, each once: the kinds of
definition that name the column, none of those that go with the column, and a table that would keep only generated
columns. -/
def CatalogTable.dependencies (index : Nat) (table : CatalogTable) : List TableDependency :=
  (if table.uniqueKeys.any (·.contains index) then [.keys] else []) ++
    (if (table.checksAfterDrop index).any (·.condition.readsColumn index) then [.checks] else []) ++
    (if table.generatedReads index then [.generated] else []) ++
    (if table.foreignNames index then [.foreign] else []) ++
    (if table.leavesOnlyGenerated index then [.onlyGenerated] else [])

/-- The written spelling of the first name in the text of a CHECK constraint that is the column at
{lit}`index`: none when the text has no such name, writes it with a quote, or qualifies a name with the table, because
the error of SQLite then prints more than the name. -/
def CheckText.writtenColumn? (index : Nat) (text : CheckText) : Option Identifier :=
  if text.names.any (·.target == .table) then none
  else match text.names.find? (·.target == .column index) with
    | some name =>
      if name.quote == .none then
        (String.fromUTF8? (text.text.toUTF8.extract name.start name.stop)).map Identifier.ofString
      else none
    | none => none

/-- The error of the table for the one kind of definition that names the column, or the restriction when the model
does not know the spelling of that definition. {lit}`declared` is the column as the table declares it. -/
def CatalogTable.dependencyFailure (index : Nat) (declared name : Identifier) (table : CatalogTable) :
    TableDependency → RenameFailure
  | .checks =>
    match ((table.checksAfterDrop index).find? (·.condition.readsColumn index)).bind (·.source) with
    | some text => match text.writtenColumn? index with
      | some written => .prepare (.dependentObject .table name .afterDropColumn (.expression (.noSuchColumn written)))
      | none => .restricted .alterDrop
    | none => .restricted .alterDrop
  | .keys | .generated =>
    if table.exactNames && !table.quotedRename then
      .prepare (.dependentObject .table name .afterDropColumn (.expression (.noSuchColumn declared)))
    else .restricted .alterDrop
  | .foreign =>
    if table.exactNames && !table.quotedRename then
      .prepare (.dependentObject .table name .afterDropColumn (.expression (.unknownForeignKeyColumn declared)))
    else .restricted .alterDrop
  | .onlyGenerated => .prepare (.dependentObject .table name .afterDropColumn (.expression .onlyGeneratedColumns))

/-- The failure of the table itself after the drop: none when nothing names the column, the error of the kind when
one kind of definition does, and a restriction when several kinds do, because SQLite then reports the first that
it parses and the model does not order them. -/
def CatalogTable.dropFailure? (index : Nat) (declared name : Identifier) (table : CatalogTable) :
    Option RenameFailure :=
  match table.dependencies index with
  | [] => none
  | [kind] => some (table.dependencyFailure index declared name kind)
  | _ :: _ :: _ => some (.restricted .alterDrop)

/-- Whether a trigger of the table at the catalog position names the column in the column list of
{lit}`UPDATE OF`. SQLite keeps such a name, which no column has, and the model does not describe a later column
of that name. -/
def CatalogTrigger.updatesColumn (declared tableName : Identifier) (trigger : CatalogTrigger) : Bool :=
  trigger.table.sameName tableName && match trigger.event with
    | .update names => names.any (·.sameName declared)
    | .insert | .delete => false

/-! Name resolution of ALTER TABLE DROP COLUMN. The checks follow {lit}`sqlite3AlterDropColumn` of SQLite 3.51.0:
the table, then the column, then the two schema tests that bracket the edit of the table text. A statement that
passes them is {lit}`Resolved.Statement.dropColumn` with the catalog after the drop ({lit}`Catalog.dropColumn`);
when the drop fails, the statement is a prepare error of SQLite, or the model restriction
{lit}`RestrictionKind.alterDrop` for a drop that the model cannot describe. -/

/-- Whether one view or trigger of the catalog resolves, in a schema test of SQLite. A table and an index have no
text that the test of this pass reads. -/
def checkLateObject (context : ResolveContext) (catalog : Catalog) (phase : DependentPhase) (position : Nat)
    (object : CatalogObject) (env : ReadEnvironment := {}) : Except RenameFailure Unit :=
  match object.entry with
  | .view view => checkView context catalog object.name phase view env
  | .trigger trigger => checkTrigger context catalog position object.name phase trigger env
  | .table _ | .index _ => pure ()

/-- Whether one object of the catalog is in order after the drop of the column at {lit}`index` of the table at
{lit}`target`, in the second schema test of SQLite. {lit}`object` is the object of the catalog before the drop, with the positions
of the columns before it; {lit}`stored` is the catalog after the drop, in which a view or a trigger resolves. The table fails
when a definition still names the column ({name}`CatalogTable.dropFailure?`), an index of the table fails when it
reads the column, and a view or a trigger fails when it no longer resolves in {lit}`stored`. A trigger with
{lit}`UPDATE OF` the column is a restriction. -/
def checkDroppedObject (context : ResolveContext) (stored : Catalog) (target index : Nat) (table : CatalogTable)
    (declared tableName : Identifier) (position : Nat) (object : CatalogObject) (env : ReadEnvironment := {}) : Except RenameFailure Unit :=
  match object.entry with
  | .table _ => match (if position = target then table.dropFailure? index declared object.name else none) with
    | some failure => throw failure
    | none => pure ()
  | .index definition =>
    if definition.readsColumn target index then
      if definition.exactNames && !table.quotedRename then
        throw (.prepare (.dependentObject .index object.name .afterDropColumn (.expression (.noSuchColumn declared))))
      else throw (.restricted .alterDrop)
    else pure ()
  | .view _ => checkLateObject context stored .afterDropColumn position object (env.forDefinition stored)
  | .trigger trigger =>
    if trigger.updatesColumn declared tableName then throw (.restricted .alterDrop)
    else checkLateObject context stored .afterDropColumn position object (env.forDefinition stored)

/-- The two schema tests of SQLite around the edit: the first finds a view or a trigger that does not resolve
in the catalog as it is, the second finds an object that fails after the drop. The first failure of a test, in
schema order, is the error. -/
def dropColumnTests (context : ResolveContext) (catalog : Catalog) (target index : Nat) (table : CatalogTable)
    (declared tableName : Identifier) (env : ReadEnvironment := {}) : Except RenameFailure Unit := do
  catalog.zipIdx.forM fun (object, position) => checkLateObject context catalog .current position object (env.forDefinition catalog)
  let stored := catalog.dropColumn target index
  catalog.zipIdx.forM fun (object, position) =>
    checkDroppedObject context stored target index table declared tableName position object env

/-- The resolution of a drop that passed the checks of SQLite on the table and the column: the failure of a
schema test, the restriction when the model cannot run the drop ({name}`Catalog.droppable`, or a catalog that the
limits do not allow), or the drop with the catalog after it. -/
def finishDropColumn (context : ResolveContext) (catalog : Catalog) (target index : Nat) (table : CatalogTable)
    (declared tableName : Identifier) (env : ReadEnvironment := {}) : StatementResolution :=
  match dropColumnTests context catalog target index table declared tableName env with
  | .error failure => failure.resolution catalog
  | .ok () =>
    if catalog.droppable target index && (catalog.dropColumn target index).supported context.profile.limits then
      .ok (.dropColumn target index (catalog.dropColumn target index), catalog.dropColumn target index)
    else restrict [] .alterDrop

/-- Resolve ALTER TABLE DROP COLUMN. Path 0 is the table and path 1 the column. The checks are, in this order: a
schema table is found under every name of it and may not be altered; the table or view exists; the table is no
system table; the target is no view; the table has the column; the column is no part of the primary key and has
no UNIQUE constraint; the table has another column. Then the schema tests run ({name}`finishDropColumn`). -/
def resolveDropColumn (context : ResolveContext) (catalog : Catalog) (tableName column : Identifier)
    (columnToken : String) (env : ReadEnvironment := {}) : StatementResolution :=
  match schemaTableName? tableName with
  | some reported => prepareError catalog (.expression (.tableMayNotBeAltered reported))
  | none => match catalog.alterTarget tableName with
    | none => prepareError catalog (.noSuchTable tableName)
    | some (position, target) =>
      if reservedName target.name then prepareError catalog (.expression (.tableMayNotBeAltered target.name))
      else match target.entry with
        | .view _ => prepareError catalog (.dropColumn (.view target.name))
        | .table table => match columnPosition table.columns column with
          | none => prepareError catalog (.renameNoSuchColumn columnToken)
          | some index =>
            if table.primaryKey.contains index || table.rowidAlias == some index then
              prepareError catalog (.dropColumn (.primaryKey column))
            else if table.inlineUnique.contains index then prepareError catalog (.dropColumn (.unique column))
            else if table.columns.length ≤ 1 then prepareError catalog (.dropColumn (.lastColumn column))
            else finishDropColumn context catalog position index table
              ((table.columns[index]?.map (·.name)).getD column) target.name env
        | .index _ | .trigger _ => restrict [] .alterDrop

end Belay.Sqlite.Model
