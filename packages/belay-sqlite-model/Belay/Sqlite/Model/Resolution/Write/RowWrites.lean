module

public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.NameTrace
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Resolution.Write.Assignments
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import Belay.Sqlite.Model.Resolution.Select.Operands
import Belay.Sqlite.Model.Resolution.Write.ConflictPolicy

public section

set_option doc.verso true

/-! During preparation a constant expression can become a stored cell with its name trace. -/

namespace Belay.Sqlite.Model

/-- One {lit}`VALUES` item, a constant expression of a write (ADR 0012, slices 3a and
6e2): the expression resolved as a query expression with no column in scope and an
aggregate as SQLite's {lit}`misuse of aggregate function`. Its value, so {lit}`1 + 2` is 3
and {lit}`CAST('7' AS INTEGER)` is 7, computed at the clock value 0, which it does not
read; or the expression when it reads the clock or a parameter, or names a subquery of the statement
({lit}`shapes`, {lit}`Resolved.Expr.namesSubquery`). An identifier, a rowid name included, is
a double-quoted string or {lit}`no such column`, as no table is in scope. A value whose
JSON function may fail is a model restriction, because the model does not describe when
SQLite evaluates a constant. The value is not yet stored with the column's affinity
({lit}`fullCells` stores it). In a trigger's body, {lit}`scope` has the trigger's rows (ADR
0018, D5), and an item that names them stays an expression too; elsewhere it is empty. The
trace holds the names of the item, with paths relative to the item. -/
def constantCellTraced (dqs : Bool) (shapes : SubqueryShapes) (expression : Syntax.Expr) (scope : Scope := []) :
    Traced ValueIssue Resolved.Cell := do
  let operand ← resolveOperandTraced dqs scope shapes true expression
  if operand.1.readsClock || operand.1.readsRunValue || operand.1.any Resolved.Expr.namesSubquery ||
      mentionsColumn scope expression then
    if operand.1.any Resolved.Expr.isFallibleCall then throw (.restriction [] .constantFunctionError)
    else pure (.expression operand.1)
  else if operand.1.mayFailOn (.plain 0) [] then throw (.restriction [] .constantFunctionError)
  else pure (.value (operand.1.eval (.plain 0) []))

/-! The cells of a resolved INSERT row (ADR 0012, slices 3a and 6e2; ADR 0013, D6). A
{lit}`VALUES` item or an omitted column gets its value at resolution, stored with the
column's affinity; one whose value reads the statement's clock, such as
{lit}`CURRENT_TIMESTAMP` or {lit}`DEFAULT CURRENT_TIMESTAMP`, stays an expression
({lit}`Resolved.Cell.expression`), which the execution evaluates at the statement's clock
value and stores. -/

/-- The cell of an omitted column: its default ({name}`defaultValue`) stored with the
column's affinity; or a resolved expression evaluated on insertion, such as
{lit}`DEFAULT CURRENT_TIMESTAMP`. -/
def omittedCell (column : CatalogColumn) : Except ValueIssue Resolved.Cell :=
  match column.defaultValue with
  | some { form := .clock keyword, .. } => .ok (.expression (.now keyword))
  | some { form := .expression term, .. } => .ok (.expression term)
  | some { form := .literal .., .. } | some { form := .negatedBoolean _, .. } | none =>
    (defaultValue column).map fun value => .value (Value.store column.affinity value)

/-- A written cell stored with a column's affinity: a value is stored ({name}`Value.store`);
an expression stays as it is, and the execution stores its value. -/
def Resolved.Cell.stored (affinity : Affinity) : Resolved.Cell → Resolved.Cell
  | .value written => .value (Value.store affinity written)
  | .expression term => .expression term

/-- One full row of cells in table order: the written cell of a named column stored with
the column's affinity ({name}`Resolved.Cell.stored`), or the cell of an omitted column
({name}`omittedCell`). -/
def fullCells (columns : List CatalogColumn) (positions : List Nat) (row : List Resolved.Cell) :
    Except ValueIssue (List Resolved.Cell) :=
  resolveAll (fun position column => match positions.idxOf? position with
    | some written => .ok ((row[written]?.getD (.value .null)).stored column.affinity)
    | none => omittedCell column) columns

/-! Resolution of the {lit}`ON CONFLICT` clauses of INSERT (ADR 0012, amendment 4,
slice 5c), as SQLite 3.51.0's {lit}`sqlite3UpsertAnalyzeTarget` and
{lit}`sqlite3UpsertDoUpdate` do it. A target names the columns of one key; the values
and the filter of {lit}`DO UPDATE` read the table's row by unqualified or qualified
names and the proposed row as {lit}`excluded.column`. Paths are relative to the clause
list: clause {lit}`i` is {lit}`[i]`, its target {lit}`[i, 0]`, and the assignments and
the filter of its action {lit}`[i, 1, 0]` and {lit}`[i, 1, 1]`. -/

/-- The scope of {lit}`DO UPDATE`: the table, read from the catalog at {lit}`position` when it is
known, then {lit}`excluded` with the same columns and the same position. Every column of {lit}`excluded` is merged
({name}`ScopeSource.merged`), so an unqualified name reads the table's column and only
{lit}`excluded.column` reads the proposed row, as in SQLite. Both have a rowid unless the table is
{lit}`WITHOUT ROWID`. -/
def upsertScope (tableName : Identifier) (columns : List CatalogColumn) (hasRowid : Bool := true)
    (position : Option Nat := none) : Scope :=
  [{ name := tableName, columns, hasRowid, catalogPosition := position },
   { name := (name! "excluded"), columns, offset := columns.length, merged := List.range columns.length, hasRowid,
     role := .proposedRow, catalogPosition := position }]

/-- The key that a conflict target names: the first key of columns without filter
({name}`UniqueKey.columns?`) whose columns are the target's columns, in any order. An
unknown name is {lit}`no such column: %s`; a target that is no such key, also one that
repeats a column or names only a partial or expression index, is
{name}`ExprError.conflictTargetMismatch`. Each name is recorded at its place in the target, as the
column of the table that it names. -/
def targetKeyTraced (columns : List CatalogColumn) (scope : Scope) (keys : List UniqueKey)
    (names : List Identifier) : Traced ValueIssue (List Nat) := do
  let positions ← resolveAllTraced (fun index name => do
    let located : Except ValueIssue Nat := match columnPosition columns name with
      | some position => .ok position
      | none => .error (.prepare (.noSuchColumn name))
    Traced.record (columnTargetOccurrence scope [index] name located.toOption .error)
    located) names
  match (keys.filterMap UniqueKey.columns?).find? fun key =>
      key.length == positions.length && key.all positions.contains with
  | some key => pure key
  | none => throw (.prepare .conflictTargetMismatch)

/-- Resolve the optional target of a clause at {lit}`clause` ({name}`targetKeyTraced`). The names of
the target are at {lit}`[clause, 0, index]`. -/
def resolveConflictTargetTraced (columns : List CatalogColumn) (scope : Scope) (keys : List UniqueKey) (clause : Nat) :
    Option (List Identifier) → Traced ValueIssue (Option (List Nat))
  | none => pure none
  | some names => (Traced.map some (targetKeyTraced columns scope keys names)).under [clause, 0]

/-- Resolve the optional filter of {lit}`DO UPDATE` of a clause at {lit}`clause` as a
condition. -/
def resolveConflictFilterTraced (dqs : Bool) (scope : Scope) (clause : Nat) :
    Option Syntax.Expr → Traced ValueIssue (Option Resolved.Expr)
  | none => pure none
  | some term => Traced.map some (Traced.condition [clause, 1, 1] (resolveOperandTraced dqs scope {} true term))

/-- Resolve the action of a clause at {lit}`clause`: {lit}`DO NOTHING` as it is;
{lit}`DO UPDATE` with its assignments in order, then its filter as a condition, over
the scope ({name}`upsertScope`). A column assigned twice is
{name}`RestrictionKind.updateColumnTwice`. A {lit}`DO UPDATE` without target on a table
with more than one key is {name}`RestrictionKind.conflictWithoutTarget`. The assignments are at
{lit}`[clause, 1, 0]` and the filter at {lit}`[clause, 1, 1]`. -/
def resolveConflictActionTraced (dqs : Bool) (scope : Scope) (keys : List UniqueKey) (clause : Nat)
    (targeted : Bool) (rowid : Option (Option Nat)) :
    Syntax.ConflictAction → Traced ValueIssue Resolved.ConflictAction
  | .nothing => pure .nothing
  | .update assignments filter => do
    let resolved ← (resolveAllTraced (resolveAssignmentTraced dqs scope {} [] (fun _ => .restriction [] .upsertGenerated)
      rowid) assignments).under [clause, 1, 0]
    let resolvedFilter ← resolveConflictFilterTraced dqs scope clause filter
    if (resolved.map Prod.fst).eraseDups.length != resolved.length then
      throw (.restriction [clause, 1, 0] .updateColumnTwice)
    else if !targeted && keys.length > 1 then throw (.restriction [clause] .conflictWithoutTarget)
    else pure (.update resolved resolvedFilter)

/-- Qualify target columns, including the proposed row of an upsert,
with the schema chosen for the write. -/
def ReadEnvironment.targetScope (env : ReadEnvironment) (scope : Scope) : Scope :=
  match env.focus with
  | none => scope
  | some slot => scope.map fun source => { source with schema := slot, schemaName := env.name slot }

/-- Resolve one clause at {lit}`clause`: its target ({name}`resolveConflictTargetTraced`), then
its action ({name}`resolveConflictActionTraced`). The table was read from the catalog at
{lit}`position`. -/
def resolveConflictTraced (dqs : Bool) (tableName : Identifier) (position : Nat) (table : CatalogTable)
    (keys : List UniqueKey) (env : ReadEnvironment) (clause : Nat) (written : Syntax.ConflictClause) :
    Traced ValueIssue Resolved.ConflictClause := do
  let scope := env.targetScope (upsertScope tableName table.columns (!table.withoutRowid) (some position))
  let target ← resolveConflictTargetTraced table.columns scope keys clause written.target
  let action ← resolveConflictActionTraced dqs scope keys clause target.isSome
    (if table.withoutRowid then none else some table.rowidAlias) written.action
  pure { target, action }

/-! Resolution of UPDATE (ADR 0012, amendment 1, "Resolved forms"): each {lit}`SET`
value is an expression over the table's columns, and the {lit}`WHERE` filter is a
condition, both resolved as in {lit}`SELECT`. A value that names no column folds to
the literal of its stored value. A value that reads the row may not assign a column of
a unique key: that is a model restriction. -/

/-- The expression scope of an UPDATE or DELETE. For {lit}`t AS x`, use the alias
for assignments, the filter and their subqueries. Use {lean}`none` for {lit}`RETURNING`,
where SQLite sees {lit}`t`. A subquery gets its catalog position from the write resolver. -/
def writtenScope (tableName : Identifier) (alias : Option Identifier) (position : Option Nat)
    (table : CatalogTable) (env : ReadEnvironment := {}) : Scope :=
  let scope := Scope.singleAt position (alias.getD tableName) table.columns (!table.withoutRowid) alias.isSome
  env.targetScope scope

/-- A write declares its alias in a separate field of the statement. -/
def writeAliasTrace (field : Nat) (alias : Option Identifier) : NameTrace :=
  alias.toList.map fun name =>
    { path := [field], role := .aliasDeclaration, name := some name, result := .declares }

/-- Resolve UPDATE. Path 1 is the assignment list, path 2 the filter and path 3 the
{lit}`RETURNING` columns, which resolve last. The assignments resolve in order, then
the filter as a condition; then a column assigned twice is a model restriction. A
{lit}`SET` value that reads the row for a key column is the restriction
{name}`RestrictionKind.rowDependentKey` of its assignment. A table with a constraint
algorithm other than ABORT is {name}`RestrictionKind.constraintAlgorithmUpdate`, after
every other check. The values and the filter may name the statement's resolved subqueries,
whose shapes are {lit}`shapes`. In a trigger's body, the values and the filter also see the
trigger's rows {lit}`trigger`, after the table's cells (ADR 0018, D5). A view target is {name}`resolveViewModify`.
The trace holds the table at path 0, the optional alias at path 5, then the names of the assignments, the filter and the
{lit}`RETURNING` columns, in the order in which the resolver reaches them. -/
def resolveUpdateTraced (context : ResolveContext) (catalog : Catalog) (tableName : Identifier) (alias : Option Identifier)
    (assignments : List (Identifier × Syntax.Expr)) (filter : Option Syntax.Expr)
    (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query) (shapes : SubqueryShapes)
    (trigger : Option TriggerRow := none) (env : ReadEnvironment := {}) : TracedResolution :=
  let dqs := context.profile.dqsDml
  Traced.withTarget catalog (env.focus.getD .main) tableName false (Traced.lift (resolveViewModify catalog tableName))
    (Traced.lift (prepareError catalog (.noSuchTable tableName))) fun position table =>
  let keys := catalog.uniqueKeys position table
  Traced.recordAll (writeAliasTrace 5 alias) >>= fun _ =>
  let scope := writtenScope tableName alias (some position) table env
  let around := (trigger.map (·.scope table.columns.length)).getD []
  Traced.stage catalog [1] (resolveAllTraced (fun item => resolveAssignmentTraced dqs scope shapes
      (keys.flatMap (·.reads table.columns.length)) (fun name => .prepare (.updateGenerated name))
      (if table.withoutRowid then none else some table.rowidAlias) item around) assignments) fun resolved =>
  Traced.stage catalog [2] (resolveWriteFilterTraced dqs (scope ++ around) shapes filter) fun resolvedFilter =>
  let positions := resolved.map Prod.fst
  if positions.eraseDups.length != positions.length then Traced.lift (restrict [1] .updateColumnTwice)
  else Traced.stage catalog [updateReturningField] (resolveReturningTraced dqs
      (writtenScope tableName none (some position) table env) returning) fun columns =>
    if (catalog.keyAlgorithms position table).all (· == .abort) &&
        table.columns.all (·.notNullAlgorithm == .abort) then
      Traced.ok (.update position resolved resolvedFilter columns subqueries, catalog)
    else Traced.lift (restrict [] .constraintAlgorithmUpdate)

/-- The resolution of an UPDATE: {name}`resolveUpdateTraced` without its trace. -/
def resolveUpdate (context : ResolveContext) (catalog : Catalog) (tableName : Identifier) (alias : Option Identifier)
    (assignments : List (Identifier × Syntax.Expr)) (filter : Option Syntax.Expr)
    (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query) (shapes : SubqueryShapes)
    (trigger : Option TriggerRow := none)
    (env : ReadEnvironment := {}) : StatementResolution :=
  (resolveUpdateTraced context catalog tableName alias assignments filter returning subqueries shapes trigger env).drop

/-! Resolution of DELETE (ADR 0012, amendment 1, slice 3c): the {lit}`WHERE` filter is a
condition, resolved as in {lit}`SELECT`, and the {lit}`RETURNING` columns are resolved
over the table's columns. -/

/-- Resolve DELETE. Path 1 is the filter and path {name}`deleteReturningField` the
{lit}`RETURNING` columns. SQLite's own tables are a model restriction, as in
{lit}`SELECT`. The filter may name the statement's resolved subqueries, whose shapes are
{lit}`shapes`. In a trigger's body, the filter also sees the trigger's rows {lit}`trigger`,
after the table's cells (ADR 0018, D5). A view target is {name}`resolveViewModify`. The trace holds
the table at path 0, the optional alias at path 4, then the names of the filter and of the {lit}`RETURNING` columns. -/
def resolveDeleteTraced (context : ResolveContext) (catalog : Catalog) (tableName : Identifier) (alias : Option Identifier)
    (filter : Option Syntax.Expr) (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query)
    (shapes : SubqueryShapes) (trigger : Option TriggerRow := none) (env : ReadEnvironment := {}) : TracedResolution :=
  let dqs := context.profile.dqsDml
  Traced.withTarget catalog (env.focus.getD .main) tableName true (Traced.lift (resolveViewModify catalog tableName))
    (if reservedName tableName then Traced.lift (restrict [0] .systemTable)
      else Traced.lift (prepareError catalog (.noSuchTable tableName))) fun position table =>
  Traced.recordAll (writeAliasTrace 4 alias) >>= fun _ =>
  let scope := writtenScope tableName alias (some position) table env
  Traced.stage catalog [1] (resolveWriteFilterTraced dqs
      (scope ++ (trigger.map (·.scope table.columns.length)).getD []) shapes filter) fun resolvedFilter =>
  Traced.stage catalog [deleteReturningField] (resolveReturningTraced dqs
      (writtenScope tableName none (some position) table env) returning) fun columns =>
  Traced.ok (.delete position resolvedFilter columns subqueries, catalog)

/-- The resolution of a DELETE: {name}`resolveDeleteTraced` without its trace. -/
def resolveDelete (context : ResolveContext) (catalog : Catalog) (tableName : Identifier) (alias : Option Identifier)
    (filter : Option Syntax.Expr) (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query)
    (shapes : SubqueryShapes) (trigger : Option TriggerRow := none)
    (env : ReadEnvironment := {}) : StatementResolution :=
  (resolveDeleteTraced context catalog tableName alias filter returning subqueries shapes trigger env).drop

/-! Name resolution of INSERT and UPDATE. The checks follow the order of SQLite
3.51.0's {lit}`sqlite3MultiValues`, {lit}`sqlite3Insert` and {lit}`sqlite3Update`.
A resolved INSERT row has one value for each table column in table order: a named
column gets the written value and every other column its default. -/

/-- Resolve INSERT. Path 1 is the column list, path 2 the rows, path 3 the
{lit}`ON CONFLICT` clauses ({name}`resolveConflictTraced`) and path 5 the {lit}`RETURNING`
columns. An INSERT without clauses whose algorithms are all ABORT
({name}`insertPolicy`) is {name}`Resolved.Statement.insert`; any other INSERT is
{name}`Resolved.Statement.upsert`. The values may name the statement's resolved subqueries,
whose shapes are {lit}`shapes`. A view target is {name}`resolveViewModify`, after the check of the rows.
The trace holds the table at path 0, the names of the column list, the names of the values, of the
clauses and of the {lit}`RETURNING` columns, in the order in which the resolver reaches them. -/
def resolveInsertTraced (context : ResolveContext) (catalog : Catalog) (tableName : Identifier)
    (names : Option (List Identifier)) (rows : List (List Syntax.Expr)) (conflicts : List Syntax.ConflictClause)
    (algorithm : Option ConflictAlgorithm) (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query)
    (shapes : SubqueryShapes) (trigger : Option TriggerRow := none) (env : ReadEnvironment := {}) : TracedResolution :=
  let dqs := context.profile.dqsDml
  let width := (rows.head?.map List.length).getD 0
  if rows.any (·.length != width) then Traced.lift (prepareError catalog (.expression .valuesDiffer)) else
  Traced.withTarget catalog (env.focus.getD .main) tableName false (Traced.lift (resolveViewModify catalog tableName))
    (Traced.lift (prepareError catalog (.noSuchTable tableName))) fun position table =>
  let scope := writtenScope tableName none (some position) table env
  if insertRowidTarget table names then Traced.lift (restrict [1] .rowidName) else
  Traced.stage catalog [1] ((insertPositionsTraced tableName table.columns scope names).mapError ValueIssue.prepare)
    fun positions =>
  let around := (trigger.map (·.scope 0)).getD []
  Traced.stage catalog [2] (resolveAllTraced (fun row values =>
      ((resolveAllTraced (fun column item => (constantCellTraced dqs shapes item around).underTrace [column])
        values).mapError (·.under [row])).underTrace [row]) rows) fun values =>
  if names.isNone && width != positions.length then
    Traced.lift (prepareError catalog (.expression (.valueCount tableName positions.length width)))
  else if names.isSome && width != positions.length then
    Traced.lift (prepareError catalog (.expression (.valuesForColumns width positions.length)))
  else if positions.eraseDups.length != positions.length then
    Traced.lift (restrict [1] .insertColumnTwice)
  else Traced.stage catalog [2] (Traced.lift (resolveAll (fun _ row => fullCells table.columns positions row) values))
    fun full =>
  let keys := catalog.uniqueKeys position table
  Traced.stage catalog [3] (resolveAllTraced (resolveConflictTraced dqs tableName position table keys env) conflicts)
    fun clauses =>
  Traced.stage catalog [insertReturningField] (resolveReturningTraced dqs scope returning) fun columns =>
  let policy := catalog.writePolicy position table algorithm
  if policy.mixed then Traced.lift (restrict [] .mixedConflictAlgorithms)
  else if replacesDefault table policy then Traced.lift (restrict [] .replaceDefault)
  else if clauses.isEmpty && policy.aborts then Traced.ok (.insert position full columns subqueries, catalog)
  else Traced.ok (.upsert position full clauses columns algorithm subqueries, catalog)

/-- The resolution of an INSERT: {name}`resolveInsertTraced` without its trace. -/
def resolveInsert (context : ResolveContext) (catalog : Catalog) (tableName : Identifier)
    (names : Option (List Identifier)) (rows : List (List Syntax.Expr)) (conflicts : List Syntax.ConflictClause)
    (algorithm : Option ConflictAlgorithm) (returning : List Syntax.ResultColumn) (subqueries : List Resolved.Query)
    (shapes : SubqueryShapes) (trigger : Option TriggerRow := none)
    (env : ReadEnvironment := {}) : StatementResolution :=
  (resolveInsertTraced context catalog tableName names rows conflicts algorithm returning subqueries shapes trigger env).drop

end Belay.Sqlite.Model
