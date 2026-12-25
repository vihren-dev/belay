module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Ddl.Rewrite
public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.NameTrace
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.SelectResolution
import Belay.Sqlite.Model.Resolution.Write.ResolveTriggers

public section

set_option doc.verso true

/-! Renaming a column requires identifying its references in views and triggers. -/

namespace Belay.Sqlite.Model

/-- Whether the source is the current table at this local position in the selected schema. -/
def SourceRef.namesTable (source : SourceRef) (position : Nat) (schema : SchemaId := .main) : Bool :=
  source.kind == .baseTable && source.origin == .current schema && source.position == some position

/-- Whether the binding is the column at the index of the table at the position. The columns of
{lit}`NEW` and {lit}`OLD` are those of the table of the trigger; {lit}`triggerOn` tells whether that is the
table at the position. -/
def Binding.isColumnOf (binding : Binding) (position index : Nat) (triggerOn : Bool)
    (schema : SchemaId := .main) : Bool :=
  binding.column.index == index && match binding.source.kind with
    | .baseTable => binding.source.namesTable position schema
    | .triggerRow => triggerOn && binding.source.origin == .current schema
    | .initialTable | .storedView | .commonTable | .derivedTable | .tableFunction | .proposedRow => false

/-! The text of a CHECK constraint after a rename (ADR 0019, D4). SQLite keeps the source text of a CHECK
constraint, rewrites the name tokens in it, and reports the label of an unnamed constraint as the dequoted
text, so the label changes with the text. A constraint with a {lit}`CONSTRAINT name` keeps its label and its
condition. The conditions are resolved forms that read columns by position, so a rename changes no condition. -/

open Syntax

/-- The bytes of a quoted text up to its closing quote {lit}`close`, a doubled closing quote standing for one
quote ({lit}`sqlite3Dequote`). A text that ends before a closing quote gives the bytes read so far. For example,
the bytes of {lit}`a""b"` with the closing quote {lit}`"` are those of {lit}`a"b`. -/
def dequoteBytes (close : UInt8) : List UInt8 → List UInt8
  | [] => []
  | byte :: more =>
    if byte == close then
      match more with
      | next :: after => if next == close then close :: dequoteBytes close after else []
      | [] => []
    else byte :: dequoteBytes close more

/-- SQLite's {lit}`sqlite3Dequote` of a text: a text that starts with a quote ({lit}`'`, {lit}`"`, {lit}`` ` ``
or {lit}`[`) becomes the characters up to the closing quote, a doubled quote standing for one quote; another text
stays. A label is the dequoted text of the constraint, so a text that starts with a quoted table name
({lit}`"u v".a > 0`) has the label {lit}`u v`. For example, the dequoted text {lit}`"a b".c` is {lit}`a b`. -/
def dequoteLabel (text : String) : String :=
  let bytes := text.toUTF8.toList
  match bytes with
  | [] => text
  | first :: rest =>
    let close : Option UInt8 :=
      if first == 39 || first == 34 || first == 96 then some first else if first == 91 then some 93 else none
    match close with
    | none => text
    | some close => (String.fromUTF8? (ByteArray.mk (dequoteBytes close rest).toArray)).getD text

/-- Whether the text has a double quote that no name token of the text covers: a double-quoted string in the
CHECK constraint, or one inside a single-quoted string. SQLite rewrites such a string to single quotes at every
column rename ({lit}`renameQuotefix`), which the model does not write into the text, so a column rename of a table
with such a text is a restriction. For example, {lit}`a > 0 AND "x" = 1` has a loose quote when {lit}`"x"` is no column. -/
def CheckText.hasLooseQuote (text : CheckText) : Bool :=
  text.text.toUTF8.toList.zipIdx.any fun (byte, index) =>
    byte == 34 && !(text.names.any fun name => name.start ≤ index && index < name.stop)

/-- The code of a label target in the path of a token: the table is 0 and the column {lit}`k` is {lit}`k + 1`.
It lets {lit}`CheckText.rename` reuse the token rewrite of {name}`SourceText.replaceTokens`. -/
def LabelTarget.code : LabelTarget → Nat
  | .table => 0
  | .column position => position + 1

/-- The text of a CHECK constraint with the tokens of the target written with the new name: the same rewrite
as for the text of a result column. None when the tokens do not lie in the text. -/
def CheckText.rename (target : LabelTarget) (style : RenameStyle) (new : Identifier) (text : CheckText) :
    Option CheckText := do
  let source : SourceText := { text := text.text, tokens := text.names.map fun name =>
    { paths := [[name.target.code]], start := name.start, stop := name.stop, quote := name.quote } }
  let renamed ← source.replaceTokens fun token =>
    if token.paths == [[target.code]] then
      let quote := style.quote token.quote
      some (quote, quote.render new.text)
    else none
  pure { text := renamed.text, names := (text.names.zip renamed.tokens).map fun (name, token) =>
    { name with start := token.start, stop := token.stop, quote := token.quote } }

/-- The constraint after a rename of the target: its text and its label follow the tokens; a constraint
without a text keeps its label. None when the tokens do not lie in the text. -/
def CheckConstraint.rename (target : LabelTarget) (style : RenameStyle) (new : Identifier)
    (check : CheckConstraint) : Option CheckConstraint :=
  match check.source with
  | none => some check
  | some text => (text.rename target style new).map fun renamed =>
    { check with source := some renamed, label := dequoteLabel renamed.text }

/-! The tables of the catalog after a rename (ADR 0019, D4). A table holds resolved forms: its CHECK
conditions, generated expressions and keys read columns by position, so a rename leaves them as they are.
What a rename changes in a table is its name or the name of one of its columns, the text and label of its
CHECK constraints, and the names that its foreign keys use for their parent, which are names as written. -/

/-- The foreign key after the table named {lit}`old` is renamed: a key whose parent is that table names the
new name. -/
def ForeignKey.renameParent (old new : Identifier) (key : ForeignKey) : ForeignKey :=
  if key.table.sameName old then { key with table := new } else key

/-- The foreign key after the column {lit}`column` of the table {lit}`parent` is renamed: a key whose parent is
that table and that names the column in its list of referenced columns names the new name. -/
def ForeignKey.renameParentColumn (parent column new : Identifier) (key : ForeignKey) : ForeignKey :=
  if key.table.sameName parent then
    { key with referenced := key.referenced.map fun name => if name.sameName column then new else name }
  else key

/-- The table with a change applied to every foreign key: those of the columns, then those of the table. -/
def CatalogTable.mapForeignKeys (change : ForeignKey → ForeignKey) (table : CatalogTable) : CatalogTable :=
  { table with
    columns := table.columns.map fun column => { column with foreignKeys := column.foreignKeys.map change },
    foreignKeys := table.foreignKeys.map change }

/-- The table with every CHECK constraint renamed for the target: the constraints of the columns, then those of
the table. None when the tokens of a text do not lie in it. -/
def CatalogTable.renameChecks (target : LabelTarget) (style : RenameStyle) (new : Identifier)
    (table : CatalogTable) : Option CatalogTable := do
  let columns ← table.columns.mapM fun column => do
    let checks ← column.checks.mapM (·.rename target style new)
    pure { column with checks }
  let checks ← table.checks.mapM (·.rename target style new)
  pure { table with columns, checks }

/-- Whether a CHECK constraint of the table has a double quote that no name covers
({name}`CheckText.hasLooseQuote`). -/
def CatalogTable.hasLooseQuote (table : CatalogTable) : Bool :=
  (table.checks ++ table.columns.flatMap (·.checks)).any fun check =>
    (check.source.map CheckText.hasLooseQuote).getD false

/-- The table with the name of the column at the index replaced. -/
def CatalogTable.renameColumnAt (index : Nat) (new : Identifier) (table : CatalogTable) : CatalogTable :=
  { table with columns := table.columns.modify index fun column => { column with name := new } }

/-- The renamed table itself after a table rename: the text of its CHECK constraints names the table with
the new name. Its foreign keys that name itself change like those of every table. -/
def CatalogTable.renamedTable (old new : Identifier) (table : CatalogTable) : Option CatalogTable :=
  (table.renameChecks .table .table new).map (·.mapForeignKeys (ForeignKey.renameParent old new))

/-- The renamed table after a column rename: the column has its new name, the text of its CHECK constraints
names the column with it, and its foreign keys that reference the column of the table itself change like
those of every table. A quoted new name is written into the text of the table and of its indexes, which the
table notes in {name}`CatalogTable.quotedRename`. -/
def CatalogTable.renamedColumn (tableName : Identifier) (index : Nat) (old new : Identifier) (quoted : Bool)
    (table : CatalogTable) : Option CatalogTable :=
  (((table.renameChecks (.column index) (.column quoted) new).map (·.renameColumnAt index new)).map
    (·.mapForeignKeys (ForeignKey.renameParentColumn tableName old new))).map
    fun renamed => { renamed with quotedRename := renamed.quotedRename || quoted }

/-- The names of the columns of the table, two of which are one name for SQLite when their folds are equal:
the first column whose name an earlier column already has, which SQLite reports as a duplicate column. -/
def CatalogTable.duplicateColumn? (table : CatalogTable) : Option Identifier :=
  (table.columns.zipIdx.find? fun (column, index) =>
    (table.columns.take index).any (·.name.sameName column.name)).map (·.1.name)

/-! Renaming a schema object can fail when a dependent view or trigger uses it. -/

/-- Why a rename does not run: a restriction of the model, or a prepare error of SQLite. -/
inductive RenameFailure where
  /-- The model does not describe how SQLite renames the names of the definition. -/
  | restricted (kind : RestrictionKind)
  /-- SQLite reports the error and changes nothing. -/
  | prepare (error : PrepareError)

/-- The failure that an issue of the resolution of a query is. -/
def SourceIssue.failure : SourceIssue → RenameFailure
  | .noSuchTable name => .prepare (.noSuchTable name)
  | .value (.prepare error) => .prepare (.expression error)
  | .value (.restriction _ kind) => .restricted kind

/-- The result of the resolution of the query of a view over a catalog, with the name trace. -/
def viewResolution (context : ResolveContext) (catalog : Catalog) (view : CatalogView)
    (env : ReadEnvironment := {}) :
    Traced SourceIssue (Resolved.Query × List Resolved.Query × Scope) :=
  resolveSelectDetailsTraced context catalog view.query view.subqueries none env

/-- Whether the statement is an INSERT with {lit}`ON CONFLICT` clauses. The names of a clause (its target and its
update) are not on the paths of the trace, so a rename of such a trigger is a restriction of the model. -/
def BodyStatement.hasConflictClauses : BodyStatement → Bool
  | .insert _ _ _ conflicts _ _ => !conflicts.isEmpty
  | .update .. | .delete .. | .select .. => false

/-! Which errors of a stored view or trigger a rename reports (ADR 0019, D4). SQLite 3.51.0 renames a
name by resolving the definition with its name resolver (the prepare of a SELECT, and the names of the
expressions of a trigger step). It does not check what only the run of a statement checks: the number of
values of an INSERT, the columns of an INSERT list, a function that does not exist, the arguments of a
function, an aggregate in a WHERE, a term of a GROUP BY or ORDER BY of a plain SELECT, or the columns of
an IN subquery. The resolver of the model reports all of these as prepare errors, and then it holds no
complete trace of the names of the definition. A rename of such a definition is a restriction of the
model; a rename reports only the errors below, which the probes of the task show for SQLite 3.51.0. -/

/-- Whether the rename reports the error of a WITH definition. SQLite reports all of them except a
recursive term with an aggregate, which it accepts until the query runs. -/
def CommonTableError.raisedByRename : CommonTableError → Bool
  | .duplicate _ | .circular _ | .columns .. | .repeatedTable _ | .repeatedReference _ | .functionCall _ => true
  | .recursiveAggregate => false

/-- Whether the rename reports the error of an expression or query inside a definition, as SQLite does. In
plain words: unknown or ambiguous names, bad joins, a HAVING without aggregates, an aggregate in GROUP BY,
the second argument of {lit}`likelihood`, and the shape of a compound SELECT. The terms of ORDER BY and GROUP BY
out of range are checked by SQLite for a compound SELECT only, and the error does not say which, so the
model leaves them to the restriction. -/
def ExprError.raisedByRename : ExprError → Bool
  | .commonTable error => error.raisedByRename
  | .view _ | .noSuchColumn _ | .ambiguousColumn _ | .noSuchSource _ | .joinUsingColumn _
  | .naturalJoinCondition | .ambiguousUsingReference _ | .noTablesSpecified | .havingNonAggregate
  | .aggregateInGroupBy | .likelihoodArgument | .compoundColumns _ | .orderByNoMatch _ => true
  | .reservedName _ | .tooManyColumns _ | .duplicateColumn _ | .multiplePrimaryKeys _ | .defaultNotConstant _
  | .tableHasNoColumn .. | .valueCount .. | .valuesForColumns .. | .valuesDiffer | .tableMayNotBeAltered _
  | .tableMayNotBeIndexed _ | .cannotAddPrimaryKey | .autoIncrementKey | .autoIncrementWithoutRowid | .primaryKeyMissing _ | .cannotAddUnique
  | .conflictingAlgorithms | .noSuchCollation _ | .foreignKeyOneColumn .. | .foreignKeyColumnCount
  | .unknownForeignKeyColumn _ | .insertGenerated _ | .updateGenerated _ | .generatedInPrimaryKey
  | .defaultOnGenerated | .errorInGenerated _ | .nondeterministicGenerated | .emptyKeyList | .onlyGeneratedColumns
  | .qualifiedGenerated | .unknownDatatype .. | .missingDatatype .. | .qualifiedIndexTerm
  | .nondeterministicIndex _ | .hexLiteralTooBig _ | .misuseOfAggregate _ | .orderByOutOfRange ..
  | .groupByOutOfRange .. | .wrongArgumentCount _ | .noSuchFunction _ | .tooManyTables | .returningSourceStar
  | .conflictTargetMismatch | .tooManyEachArguments | .subqueryColumns _ | .raiseOutsideTrigger
  | .triggerOnSystemTable | .parameterInCheck | .parameterInGenerated | .parameterInIndex _
  | .triggerVariables => false

/-- Whether the rename reports the prepare error of a definition: a table that does not exist, or an
error of {name}`ExprError.raisedByRename`. -/
def PrepareError.raisedByRename : PrepareError → Bool
  | .noSuchTable _ => true
  | .expression error => error.raisedByRename
  | .unknownDatabase _ | .temporaryQualified | .temporaryTriggerQualified | .foreignSchema ..
  | .viewVariables | .tableExists _ | .viewExists _ | .indexNameUsed _ | .tableNameUsed _ | .indexExists _
  | .noSuchView _ | .useDropTable _ | .useDropView _ | .noSuchIndex _ | .tableMayNotBeDropped _
  | .noSuchReferencedTable _ | .foreignKeyMismatch .. | .noSuchTrigger _ | .triggerExists _ | .viewModify _
  | .viewNotIndexed | .viewAddColumn | .renameTargetTaken _ | .viewNotAltered _ | .viewColumnsNotRenamed _
  | .renameNoSuchColumn _ | .viewTrigger .. | .dependentObject .. | .dropColumn _ => false

/-! Which names of a stored view or trigger a rename rewrites (ADR 0019, D4). The binding of every name is
the one that the name trace records ({lit}`resolveSelectTraced`, {lit}`resolveProgramTraced`): the rename
adds no lookup rule of its own, so it never reads a name by its spelling. A table rename rewrites the
table references and the qualifiers that name the table itself (a qualifier that names an alias stays, as
in SQLite 3.51.0). A column rename rewrites the names that are bound to the column. A name that the model
cannot rewrite with certainty, such as a column that a join merged, is a restriction, never a silent
change of another name. -/

/-- What a rename changes. -/
inductive RenameTarget where
  /-- The table at the catalog position. -/
  | table (position : Nat)
  /-- The column at the index in the table at the catalog position. -/
  | column (position index : Nat)
  deriving Repr, DecidableEq

/-- Whether the rename is a rename of a column. -/
def RenameTarget.isColumn : RenameTarget → Bool
  | .table _ => false
  | .column _ _ => true

/-- A rename: what it changes, the new name and the way SQLite writes it. -/
structure RenameRequest where
  /-- The table or column that is renamed. -/
  target : RenameTarget
  /-- The new name. -/
  new : Identifier
  /-- How the new name is written. -/
  style : RenameStyle
  /-- The slot that owns the table. Use MAIN for a single database. -/
  schema : SchemaId := .main
  /-- Focus on the catalog whose definitions are being edited. It can
  differ from the table owner for a dependent TEMP definition. -/
  env : ReadEnvironment := {}

/-- What a rename does with one occurrence of a name. -/
inductive EditDecision where
  /-- The name keeps its spelling. -/
  | keep
  /-- The name is replaced. -/
  | edit (edit : NameEdit)
  /-- The model cannot say how SQLite rewrites the name. -/
  | restricted (kind : RestrictionKind)

/-- What the rename does with an occurrence of the trace of a view or trigger. A name inside another stored
view is not exact: that view has its own rewrite. A column bound together with another column (a join that
merged them) is a restriction. A double-quoted name that is a string literal ({name}`MissingUse.textLiteral`)
is rewritten to a single-quoted string literal by a column rename, as SQLite does ({name}`NameEdit.fixQuote`); a
table rename leaves it as written. -/
def RenameRequest.decide (request : RenameRequest) (triggerOn : Bool) (occurrence : NameOccurrence) :
    EditDecision :=
  match occurrence.name with
  | none => .keep
  | some old =>
    if !occurrence.exact then .keep else
    let edit : NameEdit := { path := occurrence.path, old, new := request.new, style := request.style }
    match request.target with
    | .table position => match occurrence.result with
      | .source source => match occurrence.role with
        | .tableReference => if source.namesTable position request.schema then .edit edit else .keep
        | .qualifier => if source.namesTable position request.schema && !source.aliased then .edit edit else .keep
        | .columnReference | .columnTarget | .aliasDeclaration | .resultAlias | .comparisonSite => .keep
      | .found _ | .ambiguous _ | .missing .. | .schema _ | .resultColumn _ | .declares | .compared ..
      | .unreached _ => .keep
    | .column position index => match occurrence.result with
      | .found bindings => match occurrence.role with
        | .columnReference | .columnTarget =>
          if bindings.any (·.isColumnOf position index triggerOn request.schema) then
            if bindings.length == 1 then .edit edit else .restricted .alterRename
          else .keep
        | .tableReference | .qualifier | .aliasDeclaration | .resultAlias | .comparisonSite => .keep
      | .missing .textLiteral _ => .edit { edit with new := old, fixQuote := true }
      | .source _ | .ambiguous _ | .missing .. | .schema _ | .resultColumn _ | .declares | .compared ..
      | .unreached _ => .keep

/-- The edits of the rename for a trace, or the restriction of the first name that the model cannot rewrite. -/
def RenameRequest.edits (request : RenameRequest) (triggerOn : Bool) (trace : NameTrace) :
    Except RestrictionKind (List NameEdit) :=
  trace.foldlM (init := []) fun edits occurrence => match request.decide triggerOn occurrence with
    | .keep => pure edits
    | .edit edit => pure (edits ++ [edit])
    | .restricted kind => throw kind

/-- The view with every edit applied, or none when an edit leads to no name (a path the rewrite does not know). -/
def CatalogView.renameAll (view : CatalogView) (edits : List NameEdit) : Option CatalogView := do
  let (query, subqueries) ← edits.foldlM (init := (view.query, view.subqueries)) fun (query, subqueries) edit =>
    renameSelectAt edit query subqueries
  pure { view with query, subqueries }

/-- The trigger with every edit applied, or none when an edit leads to no name. -/
def CatalogTrigger.renameAll (trigger : CatalogTrigger) (edits : List NameEdit) : Option CatalogTrigger :=
  edits.foldlM (init := trigger) fun trigger edit => trigger.renameAt edit edit.path

/-! The views and triggers of the catalog under a rename (ADR 0019, D4). A view and a trigger are syntax that
resolves at each use, so SQLite rewrites their text. The model reads their names from the name trace of their
resolution over the catalog before the rename ({name}`Belay.Sqlite.Model.RenameRequest.edits`), and writes the new name at those
places. SQLite resolves each definition for this, so a definition that does not resolve is an error of the
rename, and so is a rewritten definition that does not resolve in the catalog after it. -/

/-- The failure as the resolution of the statement, which leaves the catalog as it is. -/
def RenameFailure.resolution (catalog : Catalog) : RenameFailure → StatementResolution
  | .restricted kind => restrict [] kind
  | .prepare error => prepareError catalog error

/-- The failure of an object: a prepare error of its definition that the rename reports
({name}`PrepareError.raisedByRename`) becomes the error of the object; any other prepare error is a
restriction, because the model then has no complete trace of the names of the definition; a restriction
stays. -/
def RenameFailure.inObject (kind : DependentKind) (name : Identifier) (phase : DependentPhase) :
    RenameFailure → RenameFailure
  | .restricted reason => .restricted reason
  | .prepare error =>
    if error.raisedByRename then .prepare (.dependentObject kind name phase error) else .restricted .alterRename

/-- Resolve stored SQL against the catalog as it stands in this pass.
Persistent definitions search only their own schema. -/
def ReadEnvironment.forDefinition (env : ReadEnvironment) (catalog : Catalog) : ReadEnvironment :=
  match env.catalogs, env.focus with
  | some catalogs, some slot =>
    let images := (catalogs.replace slot catalog).getD catalogs
    { ReadEnvironment.forWrite images slot with fixed := if slot == .temp then none else some slot }
  | _, _ => env

/-- ALTER reparses the ON clause against the complete schema, even when
the cached binding predates a TEMP table of the same name. -/
def CatalogTrigger.alterTarget (trigger : CatalogTrigger) (catalog : Catalog) (env : ReadEnvironment) :
    Catalog × ReadEnvironment :=
  match env.catalogs with
  | none => (catalog, env)
  | some catalogs =>
    if env.focus == some .temp then
      match TriggerBindings.locate catalogs trigger with
      | none => ([], env)
      | some slot => ((catalogs.get slot).getD [], ReadEnvironment.forWrite catalogs slot)
    else (catalog, env)

/-- Recheck a trigger in the schema of its firing table, retaining the
owner for lookup of body statements. -/
def triggerResolution (context : ResolveContext) (catalog : Catalog) (position : Nat)
    (trigger : CatalogTrigger) (env : ReadEnvironment) :
    Traced NodeRestriction (Except PrepareError Resolved.Program) :=
  let (target, firing) := trigger.alterTarget catalog env
  resolveProgramTraced context target position trigger firing (env.focus.getD .main) true

/-- Whether the view resolves over the catalog; the failure is the error of the view. -/
def checkView (context : ResolveContext) (catalog : Catalog) (name : Identifier) (phase : DependentPhase)
    (view : CatalogView) (env : ReadEnvironment := {}) : Except RenameFailure Unit :=
  match (viewResolution context catalog view env).drop with
  | .ok _ => .ok ()
  | .error issue => .error (issue.failure.inObject .view name phase)

/-- Whether the trigger at the position resolves over the catalog; the failure is the error of the trigger. -/
def checkTrigger (context : ResolveContext) (catalog : Catalog) (position : Nat) (name : Identifier)
    (phase : DependentPhase) (trigger : CatalogTrigger) (env : ReadEnvironment := {}) : Except RenameFailure Unit :=
  match (triggerResolution context catalog position trigger env).drop with
  | .error restriction => .error (.restricted restriction.kind)
  | .ok (.error error) => .error ((RenameFailure.prepare error).inObject .trigger name phase)
  | .ok (.ok _) => .ok ()

/-- The view after the rename. The edits come from the resolution of the view over the catalog before the
rename; a view that does not resolve there is the error of the rename. -/
def renameView (context : ResolveContext) (catalog : Catalog) (request : RenameRequest) (name : Identifier)
    (view : CatalogView) : Except RenameFailure CatalogView := do
  let resolution := viewResolution context catalog view (request.env.forDefinition catalog)
  match resolution.drop with
  | .error issue => throw (issue.failure.inObject .view name .current)
  | .ok _ => pure ()
  let edits ← (request.edits false resolution.trace).mapError .restricted
  match view.renameAll edits with
  | some renamed => pure renamed
  | none => throw (.restricted .alterRename)

/-- The table and the {lit}`UPDATE OF` columns of a trigger on the renamed table after the rename: a table rename
writes the new name of the table; a column rename writes the new name of the column in the list of
{lit}`UPDATE OF`, where {lit}`oldColumn` is the name that the column had. -/
def CatalogTrigger.renameHeader (request : RenameRequest) (oldColumn : Identifier) (trigger : CatalogTrigger) :
    CatalogTrigger :=
  match request.target with
  | .table _ => { trigger with table := request.new }
  | .column _ _ => match trigger.event with
    | .update names => { trigger with event := .update (names.map fun name =>
        if name.sameName oldColumn then request.new else name) }
    | .insert | .delete => trigger

/-- The trigger at the position after the rename, as {name}`renameView` rewrites a view: the names of its
condition and body by the trace of its program, and its table and columns by their names. The rows
{lit}`NEW` and {lit}`OLD` have the columns of the table of the trigger, so they are renamed when that is the table
of the rename. -/
def renameTrigger (context : ResolveContext) (catalog : Catalog) (request : RenameRequest) (oldColumn : Identifier)
    (position : Nat) (name : Identifier) (trigger : CatalogTrigger) : Except RenameFailure CatalogTrigger := do
  let env := request.env.forDefinition catalog
  let resolution := triggerResolution context catalog position trigger env
  match resolution.drop with
  | .error restriction => throw (.restricted restriction.kind)
  | .ok (.error error) => throw ((RenameFailure.prepare error).inObject .trigger name .current)
  | .ok (.ok _) => pure ()
  if trigger.body.any BodyStatement.hasConflictClauses then throw (.restricted .alterRename)
  let (target, firing) := trigger.alterTarget catalog env
  let renamedTable := firing.focus.getD .main == request.schema && match request.target with
    | .table table | .column table _ => (target.findTable trigger.table).map (·.1) == some table
  let edits ← (request.edits renamedTable resolution.trace).mapError .restricted
  match trigger.renameAll edits with
  | some renamed => pure (if renamedTable then renamed.renameHeader request oldColumn else renamed)
  | none => throw (.restricted .alterRename)

end Belay.Sqlite.Model
