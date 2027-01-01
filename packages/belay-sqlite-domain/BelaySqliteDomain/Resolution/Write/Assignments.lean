module

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import BelaySqliteDomain.Resolution.Scope.Bindings
public import BelaySqliteDomain.Resolution.Scope.Context
public import BelaySqliteDomain.Resolution.Scope.Errors
public import BelaySqliteDomain.Resolution.Scope.NameTrace
public import BelaySqliteDomain.Resolution.Scope.Restrictions
public import BelaySqliteDomain.Resolution.Scope.Traced
public import BelaySqliteDomain.Resolution.Select.DerivedColumns
public import BelaySqliteDomain.Values.Exec -- shake: keep
import BelaySqliteDomain.Resolution.Select.Functions
import BelaySqliteDomain.Resolution.Select.Operands

public section

set_option doc.verso true

/-! The {lit}`SET` assignments of UPDATE and of {lit}`ON CONFLICT DO UPDATE`: each value
is an expression over the sources in scope, resolved as in {lit}`SELECT`, and a value
that names no column folds to the literal of its stored value. -/

namespace Belay.Sqlite.Model

/-- The resolved value of one {lit}`SET` assignment for the column at
{lit}`position`: the literal of its stored value ({name}`Value.store`) when the
expression names no column and reads no clock and no parameter (so any clock value, 0 here,
gives its value), otherwise the expression, which the
execution evaluates on the old row, at the statement's clock value, and stores. -/
def assignedExpression (scope : Scope) (position : Nat) (expression : Syntax.Expr)
    (resolved : Resolved.Expr) : Resolved.Expr :=
  if mentionsColumn scope expression || resolved.readsClock || resolved.readsRunValue then resolved
  else .literal (Value.store (columnAffinity scope.columns position) (resolved.eval (.plain 0) []))

/-- The occurrence of a column name that sets a column of the table, at {lit}`path`: the column of the
table that the name gives, else the columns of the table (the first source of the scope) as
candidates. {lit}`use` says what a missing name is: a rowid name that the model refuses, or no such
column. -/
def columnTargetOccurrence (scope : Scope) (path : List Nat) (name : Identifier) (position : Option Nat)
    (use : MissingUse) : NameOccurrence :=
  { path, role := .columnTarget, name := some name,
    result := match position with
      | some position => .found (scope.bindingsAt [position])
      | none => .missing use (Scope.columnCandidates (scope.take 1)) }

/-- The column that the name of an assignment at {lit}`item` sets: a column of the table, or, for a
table with a rowid, a rowid name ({lit}`rowid`, {lit}`_rowid_` or {lit}`oid`), which sets the
rowid: the column of the rowid alias, and the restriction {name}`RestrictionKind.rowidName` for a
table without one. -/
def assignedPosition (scope : Scope) (rowid : Option (Option Nat)) (item : Nat) (name : Identifier) :
    Except ValueIssue Nat :=
  match columnPosition scope.columns name, rowid with
  | some position, _ => .ok position
  | none, some alias => if !rowidName name then .error (.prepare (.noSuchColumn name)) else match alias with
    | some position => .ok position
    | none => .error (.restriction [item, 0] .rowidName)
  | none, none => .error (.prepare (.noSuchColumn name))

/-- Resolve one {lit}`SET` assignment at item {lit}`item`, in SQLite's order
({lit}`sqlite3Update`): the expression first, then the column name. The column name
must name a column of the table ({lit}`no such column: %s`), or, for a table with a rowid, be a
rowid name ({name}`assignedPosition`). A
generated column is the issue {lit}`generated` of its name. A value that reads the
row for a column of a unique key ({lit}`keyColumns`) is a model restriction, and so is a
value that names no column and whose JSON function may fail. The value may name the
statement's subqueries ({lit}`shapes`). Paths are relative to the assignment list: part 0 of an
assignment is the column and part 1 the value. In a
trigger's body, {lit}`around` is the trigger's rows (ADR 0018, D5): the value sees them, and a
value that reads only them does not read the row; elsewhere it is empty. -/
def resolveAssignmentTraced (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (keyColumns : List Nat)
    (generated : Identifier → ValueIssue) (rowid : Option (Option Nat)) (item : Nat) (around : Scope := []) :
    Identifier × Syntax.Expr → Traced ValueIssue (Nat × Resolved.Expr)
  | (name, value) => do
    let operand ← (resolveOperandTraced dqs (scope ++ around) shapes true value).under [item, 1]
    let located := assignedPosition scope rowid item name
    Traced.record (columnTargetOccurrence scope [item, 0] name located.toOption
      (if rowid.isSome && rowidName name && (columnPosition scope.columns name).isNone then .rowidName else .error))
    let position ← located
    if (scope.columns[position]?.bind (·.generated)).isSome then throw (generated name)
    else if mentionsColumn scope value && keyColumns.contains position then
      throw (.restriction [item, 1] .rowDependentKey)
    else if !mentionsColumn (scope ++ around) value && !operand.1.readsClock && !operand.1.readsRunValue &&
        operand.1.mayFailOn (.plain 0) [] then
      throw (.restriction [item, 1] .constantFunctionError)
    else pure (position, assignedExpression (scope ++ around) position value operand.1)

/-- Resolve one {lit}`SET` assignment: {name}`resolveAssignmentTraced` without its trace. -/
def resolveAssignment (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (keyColumns : List Nat)
    (generated : Identifier → ValueIssue) (rowid : Option (Option Nat)) (item : Nat) (around : Scope := []) :
    Identifier × Syntax.Expr → Except ValueIssue (Nat × Resolved.Expr) :=
  fun assignment => (resolveAssignmentTraced dqs scope shapes keyColumns generated rowid item around assignment).drop

/-! Literal defaults can be checked during preparation before any row is written. -/

/-- The value of an admitted literal DEFAULT before column affinity applies.
NULL, numeric, text and blob literals are admitted, including a single sign on a
numeric literal. The frontend maps a bare name to a string. Only unquoted
TRUE and FALSE are identifier literals, and both give integers. An oversized hexadecimal literal gives SQLite's
{name}`ExprError.hexLiteralTooBig` preparation error, a SQLite rule. Time keywords and compound expressions are model restrictions.
For example, {assert}`literalDefault (.string [49]) = .ok (.text [49])`. -/
def literalDefault : Syntax.Expr → Except ValueIssue Value
  | .null => .ok .null
  | .numeric text | .positive (.numeric text) => queryNumeric text false
  | .negate (.numeric text) => queryNumeric text true
  | .string bytes => .ok (.text bytes)
  | .blob bytes => .ok (.blob bytes)
  | .identifier name quote =>
    if quote == .none && name.isKeyword (bytes! "true") then .ok (.integer 1)
    else if quote == .none && name.isKeyword (bytes! "false") then .ok (.integer 0)
    else .error (.restriction [] .unmodeledDefault)
  | .currentTime _ | .parameter _ => .error (.restriction [] .unmodeledDefault)
  | .negate _ | .positive _ | .compare .. | .and .. | .or .. | .not _
  | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast .. | .qualified .. | .collate .. | .exists _
  | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. =>
    .error (.restriction [] .unmodeledDefault)

/-! Write preparation resolves view targets, INSERT column positions and rowid assignments. -/

/-- The name of a view as the catalog spells it, or the name as written when there is none. -/
def viewCatalogName (catalog : Catalog) (view : Identifier) : Identifier :=
  (((catalog.findView view).bind fun (position, _) => catalog[position]?.map (·.name))).getD view

/-- The resolution of a write (INSERT, UPDATE or DELETE) whose target is a view: SQLite refuses it
with {lit}`cannot modify %s because it is a view`, because the model holds no INSTEAD OF trigger.
The name keeps the catalog's spelling. Before that, SQLite reads the columns of the view
({lit}`resolveViewTarget`). -/
def resolveViewModify (catalog : Catalog) (view : Identifier) : StatementResolution :=
  prepareError catalog (.viewModify (viewCatalogName catalog view))

/-- The table column positions of an INSERT column list from the name at {lit}`index`, or
{lit}`table %S has no column named %s` for the first unknown name, or
{lit}`cannot INSERT into generated column "%s"` for a generated column. Each name is recorded at
{lit}`[index]`, as the column of the table that it names, with the columns of the table as candidates
when it names none; {lit}`scope` is the scope of the table. -/
def insertPositionsFrom (tableName : Identifier) (columns : List CatalogColumn) (scope : Scope) :
    Nat → List Identifier → Traced ExprError (List Nat)
  | _, [] => pure []
  | index, name :: rest => do
    let located := columnPosition columns name
    Traced.record (columnTargetOccurrence scope [index] name located .error)
    match located with
    | some position =>
      if (columns[position]?.bind (·.generated)).isSome then throw (.insertGenerated name)
      else do
        let positions ← insertPositionsFrom tableName columns scope (index + 1) rest
        pure (position :: positions)
    | none => throw (.tableHasNoColumn tableName name)

/-- Whether the column list of an INSERT is stopped by a rowid name: the first name that is no
usable column (an unknown name, or a generated column) is {lit}`rowid`, {lit}`_rowid_` or {lit}`oid`
and the table has a rowid. SQLite stores the value in the rowid, which the model does not describe for
a column list ({name}`RestrictionKind.rowidName`); the first name decides, so that an error of an earlier
name stays an error. -/
def insertRowidTarget (table : CatalogTable) : Option (List Identifier) → Bool
  | none => false
  | some written =>
    match written.find? fun name => match columnPosition table.columns name with
      | none => true
      | some position => (table.columns[position]?.bind (·.generated)).isSome with
    | some name => !table.withoutRowid && (columnPosition table.columns name).isNone && rowidName name
    | none => false

/-- The positions that an INSERT without a column list fills: every column that is not
generated, in table order (ADR 0014, slice 5). -/
def writablePositions (columns : List CatalogColumn) : List Nat :=
  (List.range columns.length).filter fun position => (columns[position]?.bind (·.generated)).isNone

/-- The positions of the cells that an INSERT fills: those of its column list, or without a list every
column that is not generated ({name}`writablePositions`). The column list is at child 1. -/
def insertPositionsTraced (tableName : Identifier) (columns : List CatalogColumn) (scope : Scope)
    (names : Option (List Identifier)) : Traced ExprError (List Nat) :=
  Traced.retain (.insertion scope tableName names) <| match names with
  | some written => insertPositionsFrom tableName columns scope 0 written
  | none => pure (writablePositions columns)

/-- The resolved {lit}`WHERE` filter of an UPDATE or DELETE, a condition over {lit}`scope`, or none
when there is no filter. -/
def resolveWriteFilterTraced (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) :
    Option Syntax.Expr → Traced ValueIssue (Option Resolved.Expr)
  | none => pure none
  | some term => Traced.map some (Traced.condition [] (resolveOperandTraced dqs scope shapes true term))

/-! The resolution of names over a scope (ADR 0012, amendment 2, "Names"; ADR 0018, D1 and
D5): unqualified names from the query's own sources outward, qualified names over the sources of
the qualifier, the rowid names, {lit}`source.*`, and the {lit}`NEW` and {lit}`OLD` rows of a
trigger, which only a qualified name sees. -/

/-- The {lit}`NEW` and {lit}`OLD` rows of a trigger as the statements of its body see them (ADR
0018, D5): the columns of the trigger's table, and whether the event has {lit}`NEW` (INSERT and
UPDATE) and {lit}`OLD` (UPDATE and DELETE). -/
structure TriggerRow where
  /-- The columns of the trigger's table. -/
  columns : List CatalogColumn
  /-- Whether the event has {lit}`NEW`. -/
  new : Bool
  /-- Whether the event has {lit}`OLD`. -/
  old : Bool
  /-- The slot of the firing table. OLD and NEW retain it across writes to other slots. -/
  schema : SchemaId := .main

/-- The sources of the rows that the event has, at the offset: {lit}`NEW`'s cells first when
the event has it, then {lit}`OLD`'s, each with a rowid, so that {lit}`new.rowid` is the
restriction of a rowid name. -/
def TriggerRow.scope (row : TriggerRow) (offset : Nat) : Scope :=
  let new : ScopeSource := { name := name! "new", columns := row.columns, offset, trigger := true,
                             schema := row.schema, role := .triggerRow }
  let old : ScopeSource :=
    { new with name := name! "old", offset := offset + if row.new then row.columns.length else 0 }
  (if row.new then [new] else []) ++ (if row.old then [old] else [])

/-- The number of cells of the rows: one for each column in each row that the event has. -/
def TriggerRow.width (row : TriggerRow) : Nat :=
  ((if row.new then 1 else 0) + (if row.old then 1 else 0)) * row.columns.length

/-! Returning expressions record the names of the columns that a write returns. -/

/-- The field of {lit}`Syntax.Statement.insert` that holds its {lit}`RETURNING` columns, the
first step of the issue path of a {lit}`RETURNING` column. -/
def insertReturningField : Nat := 5

/-- The field of {lit}`Syntax.Statement.update` that holds its {lit}`RETURNING` columns. -/
def updateReturningField : Nat := 3

/-- The defined name of the column that a bare result expression names, as SQLite names
a result column without an alias: the column's name as declared, for an unqualified name
that reads one column ({name}`Scope.resolveName`) or a qualified name; none for any other
expression, such as a merged name of a full join, which SQLite names as written. -/
def definedName (scope : Scope) : Syntax.Expr → Option String
  | .identifier name _ => match scope.resolveName name with
    | .found _ [position] => scope.columns[position]?.map (·.name.text)
    | .found .. | .missing | .ambiguous => none
  | .qualified source column schema => match scope.resolveSchemaQualified source column schema with
    | .found _ [position] => scope.columns[position]?.map (·.name.text)
    | .found .. | .missing | .ambiguous => none
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic ..
  | .cast .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate .. | .raise .. => none

/-- The occurrence of the alias of the {lit}`RETURNING` column at {lit}`item`, at {lit}`[item, 1]`. -/
def returningAliasOccurrence (item : Nat) (alias : Identifier) : NameOccurrence :=
  { resultAliasOccurrence 0 alias with path := [item, 1] }

/-- One {lit}`RETURNING` column at position {lit}`item`: the expressions and names it
gives. The paths of its issues and occurrences start at the column's position: part 0 is the
expression and part 1 the alias, which is recorded after the expression resolved. {lit}`*` is every
visible column of the one table of the write; a {lit}`source.*` column is SQLite's
{name}`ExprError.returningSourceStar`. -/
def returningColumnTraced (dqs : Bool) (scope : Scope) (item : Nat) :
    Syntax.ResultColumn → Traced ValueIssue (List (Resolved.Expr × String))
  | .star => pure (scope.visible.map fun (position, column) => (.column position, column.name.text))
  | .sourceStar _ => throw (.prepare .returningSourceStar)
  | .expression value alias text => do
      let (resolved, _) ← (resolveOperandTraced dqs (scope.map fun s => { s with qualifier := .noSchema }) {} true value).under [item, 0]
      Traced.recordAll (alias.toList.map (returningAliasOccurrence item))
      pure [(resolved, (alias.map (·.text)).getD ((definedName scope value).getD text.text))]

/-- Whether a result column is {lit}`source.*`. -/
def Syntax.ResultColumn.isSourceStar : Syntax.ResultColumn → Bool
  | .sourceStar _ => true
  | .star | .expression .. => false

/-- The {lit}`RETURNING` columns of a write over the table's scope, in order, or the
first issue. No {lit}`RETURNING` is the empty list. SQLite expands the wildcards before
it resolves names, so a {lit}`source.*` column anywhere is
{name}`ExprError.returningSourceStar` before the issue of any other column. The trace holds the
names of the columns up to the failing one. -/
def resolveReturningTraced (dqs : Bool) (scope : Scope) (items : List Syntax.ResultColumn) :
    Traced ValueIssue (List (Resolved.Expr × String)) :=
  if items.any Syntax.ResultColumn.isSourceStar then throw (.prepare .returningSourceStar) else
  (resolveAllTraced (returningColumnTraced dqs scope) items).map List.flatten

/-- The {lit}`RETURNING` columns of a write: {name}`resolveReturningTraced` without its trace. -/
def resolveReturning (dqs : Bool) (scope : Scope) (items : List Syntax.ResultColumn) :
    Except ValueIssue (List (Resolved.Expr × String)) :=
  (resolveReturningTraced dqs scope items).drop

/-! Resolution of the {lit}`RETURNING` columns of an INSERT or UPDATE (ADR 0012,
slice 3a). SQLite resolves them as the result columns of a {lit}`SELECT` over the
written table, after the values and the filter: {lit}`*` is every column under its
defined name, an expression is evaluated over the written row and named by its
alias, the defined name of a bare column, or its source text. An aggregate is
SQLite's {lit}`misuse of aggregate function`. -/

/-- The field of {lit}`Syntax.Statement.delete` that holds its {lit}`RETURNING` columns. -/
def deleteReturningField : Nat := 2

/-! The steps of a write with the name trace. INSERT, UPDATE and DELETE resolve their parts in
stages: a stage that fails with a value issue ends the resolution with that issue, a stage that
works gives its value to the next stage. The trace of a stage holds the occurrences of its
names below the node of the stage, also when the stage fails. -/

/-- The traced resolution of one statement: the resolved statement and the catalog after it, or a
model restriction inside the statement, with the names that were decided. -/
abbrev TracedResolution := Traced NodeRestriction (Resolved.Statement × Catalog)

/-- Run a stage of a write at the child {lit}`path` of the statement, then the stage that its value
selects. A value issue ends the resolution as {name}`issueResolution` gives it: a prepare error or a
restriction at the path of the stage. The trace holds the occurrences of the stage below its path,
and, when the stage works, those of the stages after it. -/
def Traced.stage (catalog : Catalog) (path : List Nat) (step : Traced ValueIssue α)
    (next : α → TracedResolution) : TracedResolution :=
  match step.drop with
  | .error issue => ⟨issueResolution catalog path issue, step.trace.map (NameOccurrence.under path),
      .under path step.log⟩
  | .ok value => ⟨(next value).drop, step.trace.map (NameOccurrence.under path) ++ (next value).trace,
      .append (.under path step.log) (next value).log⟩

/-- The occurrence of the table that a write names, at child 0 of the statement. The table is a
source of kind {name}`SourceKind.baseTable` or {name}`SourceKind.storedView` with its catalog
position, else missing with the tables and views of the catalog as candidates; a name of one of
SQLite's own tables is refused when {lit}`refusesSystem` is true. -/
def writeTargetOccurrence (catalog : Catalog) (owner : SchemaId) (table : Identifier) (refusesSystem : Bool) : NameOccurrence :=
  let declared := fun position => (catalog[position]?.map (·.name)).getD table
  tableOccurrence [] table
    (match catalog.findTable table with
      | some (position, _) => .source { kind := .baseTable, name := declared position, index := 0, depth := 0,
                                          origin := .current owner, position := some position }
      | none => match catalog.findView table with
        | some (position, _) => .source { kind := .storedView, name := declared position, index := 0, depth := 0,
                                            origin := .current owner, position := some position }
        | none => if refusesSystem && reservedName table then .unreached .refused
          else .missing .error (catalog.referenceCandidates (.current owner)))

/-- Look up the table of a write and record it ({name}`writeTargetOccurrence`). A table of the
catalog goes on with {lit}`found`, which gets its catalog position and the table. Direct
writes to {lit}`sqlite_sequence` are outside the model. A view is
{lit}`viewCase`; any other name is {lit}`missingCase`. -/
def Traced.withTarget (catalog : Catalog) (owner : SchemaId) (table : Identifier) (refusesSystem : Bool)
    (viewCase missingCase : TracedResolution) (found : Nat → CatalogTable → TracedResolution) :
    TracedResolution :=
  let rest : TracedResolution := match catalog.findTable table with
    | some (position, entry) =>
      if table.sameName Catalog.sequenceName then Traced.lift (restrict [0] .systemTable)
      else found position entry
    | none => if (catalog.findView table).isSome then viewCase else missingCase
  ⟨rest.drop, writeTargetOccurrence catalog owner table refusesSystem :: rest.trace, rest.log⟩

/-! The catalog follows statement resolution while the trace keeps the recorded names. -/

/-- The state after a statement that is not transaction control
({name}`ResolveState.withCatalog`) with the trace of the resolution. -/
def ResolveState.withCatalogTraced (state : ResolveState) (result : TracedResolution) :
    Traced NodeRestriction (Resolved.Statement × ResolveState) :=
  ⟨state.withCatalog result.drop, result.trace, result.log⟩

end Belay.Sqlite.Model
