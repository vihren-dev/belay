module

public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Resolution.Write.Assignments
public import Belay.Sqlite.Model.Resolution.Write.StableSelfReads
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.CommonTables
import Belay.Sqlite.Model.Resolution.Select.QueryBody
import Belay.Sqlite.Model.Resolution.Select.SelectResolution -- shake: keep (Verso reference to resolveViewTarget)
import Belay.Sqlite.Model.Resolution.Select.Sources
import Belay.Sqlite.Model.Resolution.Select.Subqueries
import Belay.Sqlite.Model.Resolution.Write.ConflictPolicy
import Belay.Sqlite.Model.Resolution.Write.RowWrites -- shake: keep (Verso reference to resolveInsertTraced)

public section

set_option doc.verso true

/-! Resolution of the subqueries of a write (ADR 0018, D1): {lit}`INSERT`, {lit}`UPDATE` and
{lit}`DELETE` resolve their subqueries ({lit}`SubqueryResolution`) around the scope of the
written table, or around no table for the {lit}`VALUES` of {lit}`INSERT`, and then their own
expressions with the subqueries' shapes. A subquery that reads the written table requires a
stability check: SQLite evaluates an uncorrelated subquery once, but a correlated one over the rows
that the statement has already changed (checked natively: {lit}`UPDATE t SET a = (SELECT
count(*) FROM t AS b WHERE b.a < t.a) + 10` over 1, 2, 3 gives 10, 10, 10). -/

namespace Belay.Sqlite.Model

/-- The scope of a write's table with the catalog position of the table: the table is the first source
of the scope. -/
def Scope.withTablePosition (position : Nat) : Scope → Scope
  | [] => []
  | table :: rest => { table with catalogPosition := some position } :: rest

/-- Complete the resolution of a write to a view ({name}`resolveViewTarget`) with the names of the
write. -/
def resolveViewTargetTraced (context : ResolveContext) (catalog : Catalog) (view : Identifier)
    (written : TracedResolution) : TracedResolution :=
  ⟨resolveViewTarget context catalog view written.drop, written.trace⟩

/-- Resolve the subqueries of a write to the table {lit}`tableName`, whose syntax holds them at
child {lit}`field`, around the scope that {lit}`scopeOf` gives for the table, then the write
with them ({lit}`resolveWrite`). The optional {lit}`columnNames` supplies explicit CTE/view
output names; use the empty default for ordinary subqueries. Optional {lit}`viewRoots`
identify stored definitions whose outer names and column counts need view checks. A subquery that reads the written table directly gives
{name}`RestrictionKind.subqueryReadsTarget` unless {name}`stableUpdateRead` holds. ALTER
uses {lit}`inspectOnly` to collect name edits without executing the write.
The ordinary execution resolver still checks self-reads after rewriting. A view target is not
writable: its subqueries are not resolved, so that they cannot give an error before the error of
the view, and the write itself reports that error ({name}`resolveViewTarget`). The trace holds the
names of the subqueries, each once ({name}`Traced.settle`), then those of the write. -/
def resolveWriteSubqueriesTraced (context : ResolveContext) (catalog : Catalog) (field : Nat)
    (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : List Resolved.Query → SubqueryShapes → TracedResolution)
    (columnNames : List (Nat × List Identifier) := []) (viewRoots : List (Nat × Identifier) := [])
    (env : ReadEnvironment := {}) (inspectOnly : Bool := false) : TracedResolution :=
  if (catalog.findView tableName).isSome then resolveViewTargetTraced context catalog tableName (resolveWrite [] {}) else
  let target := catalog.findTable tableName
  let scope := (target.map fun (position, table) => (scopeOf table).withTablePosition position).getD []
  Traced.sourceStage catalog (resolveSubqueriesTraced context.profile.dqsDml catalog field (QueryScope.ofScope scope)
      subqueries columnNames viewRoots none env).settle fun (resolved, shapes) =>
    let written := resolveWrite resolved { later := shapes }
    if !inspectOnly && target.any fun (position, table) =>
        resolved.any (·.readsTable position) && !stableUpdateRead catalog tableName scope position table written.drop env then
      Traced.lift (restrict [field] .subqueryReadsTarget)
    else written

/-- The resolution of a write with its subqueries: {name}`resolveWriteSubqueriesTraced` without its
trace, for a write that has none. -/
def resolveWriteSubqueries (context : ResolveContext) (catalog : Catalog) (field : Nat) (tableName : Identifier)
    (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : List Resolved.Query → SubqueryShapes → StatementResolution)
    (columnNames : List (Nat × List Identifier) := []) (viewRoots : List (Nat × Identifier) := [])
    (env : ReadEnvironment := {}) :
    StatementResolution :=
  (resolveWriteSubqueriesTraced context catalog field tableName scopeOf subqueries
    (fun resolved shapes => Traced.lift (resolveWrite resolved shapes)) columnNames viewRoots env).drop

/-! CTE and view sources in the supported VALUES INSERT, UPDATE and DELETE forms. Expansion changes
only the indexed query list and the expressions that refer to it; ordinary write resolution
still checks the target, row rules and subqueries that read their own write target. -/

/-- Resolve a write after instantiating its used CTEs and view sources. The callback receives the index
mapping for its VALUES, SET and WHERE expressions, then the same resolved queries and
shapes as {name}`resolveWriteSubqueriesTraced`. With no needed copies the mapping is identity.
A view target is not writable: the write reports that error ({name}`resolveViewTarget`) before the
body of any source can give an error. The names of a copy of a {lit}`WITH` definition or a stored view
move to the written statement ({name}`CommonTableCopies.originalOccurrence`). -/
def resolveCommonTableWriteTraced (context : ResolveContext) (catalog : Catalog) (field : Nat)
    (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : (Nat → Nat) → List Resolved.Query → SubqueryShapes → TracedResolution)
    (env : ReadEnvironment := {}) (inspectOnly : Bool := false) : TracedResolution :=
  if (catalog.findView tableName).isSome then resolveViewTargetTraced context catalog tableName (resolveWrite id [] {}) else
  if !querySourceCopiesNeeded catalog commonTablePlaceholder subqueries none env then
    resolveWriteSubqueriesTraced context catalog field tableName scopeOf subqueries (resolveWrite id) [] [] env inspectOnly
  else Traced.sourceStage catalog (expandCommonTablesTraced catalog field commonTablePlaceholder subqueries none env)
    fun expanded =>
      let index := fun original => (expanded.rootIndexes.lookup original).getD
        (expanded.copies.queries.size + original)
      ((resolveWriteSubqueriesTraced context catalog field tableName scopeOf expanded.copies.queries.toList
        (fun resolved shapes => match expanded.copies.recursionIssue field resolved with
          | some issue => Traced.lift (issueResolution catalog [] issue)
          | none => resolveWrite index resolved shapes) expanded.copies.columnNames
          expanded.copies.viewRoots (expanded.copies.environment env) inspectOnly).mapError fun issue =>
          { issue with path := expanded.copies.originalPath field issue.path }).mapOccurrences
        (expanded.copies.originalOccurrence field)

/-- Resolve a write after instantiating its used CTEs and view sources:
{name}`resolveCommonTableWriteTraced` without its trace. -/
def resolveCommonTableWrite (context : ResolveContext) (catalog : Catalog) (field : Nat)
    (tableName : Identifier) (scopeOf : CatalogTable → Scope) (subqueries : List Syntax.Subquery)
    (resolveWrite : (Nat → Nat) → List Resolved.Query → SubqueryShapes → StatementResolution)
    (env : ReadEnvironment := {}) : StatementResolution :=
  (resolveCommonTableWriteTraced context catalog field tableName scopeOf subqueries
    (fun index resolved shapes => Traced.lift (resolveWrite index resolved shapes)) env).drop

/-! Preparation of INSERT from a query (ADR 0017, S6; ADR 0019, D4). The checks follow the order
of SQLite 3.51.0's {lit}`sqlite3Insert`, which the native probes of the task file confirm: the table
(a view is {lit}`cannot modify`), the column list, then the names of the query, then the number of
columns of the query against the number of columns to fill, then the {lit}`ON CONFLICT` clauses and
the {lit}`RETURNING` columns. The query sees no column of the written table. -/

/-- The cells of one full row of INSERT from a query, in table order: the result column of the query
that fills a named column ({name}`Resolved.SourceCell.source`, by its place in the column list), or the
cell of an omitted column ({name}`omittedCell`). -/
def sourceCells (columns : List CatalogColumn) (positions : List Nat) : Except ValueIssue (List Resolved.SourceCell) :=
  resolveAll (fun position column => match positions.idxOf? position with
    | some written => .ok (.source written)
    | none => (omittedCell column).map .cell) columns

/-- Preserve the syntax that enables raw transfer. SQLite checks the
unexpanded star and the absence of a destination list. A qualified star,
a redundant WHERE, or a RETURNING clause selects ordinary insertion. -/
def transferCells (names : Option (List Identifier)) (body : Syntax.SelectBody)
    (returning : List Syntax.ResultColumn) (cells : List Resolved.SourceCell) : List Resolved.SourceCell :=
  if names.isNone && body.columns == [.star] && body.joins.isEmpty && body.filter.isNone &&
      body.groupBy.isEmpty && body.orderBy.isEmpty && body.limit.isNone && body.compound.isNone &&
      !body.distinct && body.subqueries.isEmpty && returning.isEmpty then
    cells.map fun
      | .source i | .record i => .record i
      | .cell c => .cell c
  else cells

/-- Resolve INSERT from a query as far as SQLite prepares it. Path 1 is the column list, path 2 the
query ({name}`resolveSelectDetailsTraced` below it, as for a {lit}`SELECT` statement), path 3 the
{lit}`ON CONFLICT` clauses and path 5 the {lit}`RETURNING` columns, as for {name}`resolveInsertTraced`. The
columns of the query are counted by its names, which a compound takes from its left-most term. The
counts, the repeated column of the list ({name}`RestrictionKind.insertColumnTwice`, because SQLite
accepts it and the model does not describe which value it stores), the policies of the conflict
algorithms and the restrictions of {name}`resolveInsertTraced` follow the same rules. A statement that
SQLite prepares is {name}`Resolved.Statement.insertSelect`, which runs the rows of the query. The trace
holds the table at path 0, then the names of the column list, of the query, of the clauses and of the
{lit}`RETURNING` columns, in the order in which the resolver reaches them. -/
def resolveInsertQueryTraced (context : ResolveContext) (catalog : Catalog) (tableName : Identifier)
    (names : Option (List Identifier)) (body : Syntax.SelectBody) (conflicts : List Syntax.ConflictClause)
    (algorithm : Option ConflictAlgorithm) (returning : List Syntax.ResultColumn)
    (env : ReadEnvironment := {}) : TracedResolution :=
  let dqs := context.profile.dqsDml
  Traced.withTarget catalog (env.focus.getD .main) tableName false
    (resolveViewTargetTraced context catalog tableName (Traced.lift (resolveViewModify catalog tableName)))
    (Traced.lift (prepareError catalog (.noSuchTable tableName))) fun position table =>
  let scope := writtenScope tableName none (some position) table env
  if insertRowidTarget table names then Traced.lift (restrict [1] .rowidName) else
  Traced.stage catalog [1] ((insertPositionsTraced tableName table.columns scope names).mapError ValueIssue.prepare)
    fun positions =>
  Traced.sourceStage catalog ((resolveSelectDetailsTraced context catalog body.query body.subqueries none env).under [2])
    fun (source, subqueries, _) =>
  let width := source.names.length
  if names.isNone && width != positions.length then
    Traced.lift (prepareError catalog (.expression (.valueCount tableName positions.length width)))
  else if names.isSome && width != positions.length then
    Traced.lift (prepareError catalog (.expression (.valuesForColumns width positions.length)))
  else if positions.eraseDups.length != positions.length then
    Traced.lift (restrict [1] .insertColumnTwice)
  else Traced.stage catalog [2] (Traced.lift (sourceCells table.columns positions)) fun cells =>
  let keys := catalog.uniqueKeys position table
  Traced.stage catalog [3] (resolveAllTraced (resolveConflictTraced dqs tableName position table keys env) conflicts)
    fun clauses =>
  Traced.stage catalog [insertReturningField] (resolveReturningTraced dqs scope returning) fun columns =>
  let policy := catalog.writePolicy position table algorithm
  if policy.mixed then Traced.lift (restrict [] .mixedConflictAlgorithms)
  else if replacesDefault table policy then Traced.lift (restrict [] .replaceDefault)
  else Traced.ok (.insertSelect position (transferCells names body returning cells) source clauses columns algorithm subqueries, catalog)

/-! Preparation inspects the expressions of a statement and its trigger programs before execution. -/

namespace Resolved

/-- The expression of an INSERT cell, if it has one. -/
def Cell.expression? : Cell → Option Expr
  | .value _ => none
  | .expression term => some term

/-- The expression of a cell of INSERT from a query, if it has one: a cell that does not read the
query ({name}`SourceCell.cell`) with an expression. -/
def SourceCell.expression? : SourceCell → Option Expr
  | .source _ | .record _ => none
  | .cell fixed => fixed.expression?

/-- Every expression of a step of a trigger program that evaluation reads (ADR 0018, D5): the
expression cells of an INSERT and its clauses, the values and filters of writes, the expressions
of a query, those of each step's subqueries, and the filter and conditions of a raising SELECT. -/
def Step.expressions : Step → List Expr
  | .insert _ rows clauses _ subqueries _ =>
    rows.flatten.filterMap Cell.expression? ++ clauses.flatMap ConflictClause.expressions ++ subqueries.flatMap Query.expressions
  | .update _ assignments filter subqueries _ => assignments.map (·.2) ++ filter.toList ++ subqueries.flatMap Query.expressions
  | .delete _ filter subqueries _ => filter.toList ++ subqueries.flatMap Query.expressions
  | .query inner subqueries => inner.expressions ++ subqueries.flatMap Query.expressions
  | .raise filter arms _ => filter.toList ++ arms.map (·.1)

/-- Every expression of the trigger programs of a write's rules: the condition and the steps of
each program ({name}`Step.expressions`); none without rules. -/
def WriteRules.expressions (rules : Option WriteRules) : List Expr :=
  (rules.map fun rules => rules.programs.flatMap fun program =>
    program.condition.toList ++ program.body.flatMap Step.expressions).getD []

/-- Every expression of a statement that evaluation reads: the expression cells of INSERT
rows ({name}`Cell.expression?`), the {lit}`RETURNING` columns, the values and filters of
writes, the clauses of an upsert ({name}`ConflictClause.expressions`), the expressions of a
query ({name}`Query.expressions`), those of each statement's subqueries, and those of the trigger
programs of a write ({name}`WriteRules.expressions`), DROP TABLE's included; a schema or
transaction statement and a prepare error have none. -/
def Statement.clockExpressions : Statement → List Expr
  | .insert _ rows returning subqueries rules =>
    rows.flatten.filterMap Cell.expression? ++ returning.map (·.1) ++ subqueries.flatMap Query.expressions ++
      WriteRules.expressions rules
  | .upsert _ rows clauses returning _ subqueries rules =>
    rows.flatten.filterMap Cell.expression? ++ clauses.flatMap ConflictClause.expressions ++ returning.map (·.1) ++
      subqueries.flatMap Query.expressions ++ WriteRules.expressions rules
  | .insertSelect _ cells inner clauses returning _ subqueries rules =>
    cells.filterMap SourceCell.expression? ++ inner.expressions ++ clauses.flatMap ConflictClause.expressions ++
      returning.map (·.1) ++ subqueries.flatMap Query.expressions ++ WriteRules.expressions rules
  | .update _ assignments filter returning subqueries rules =>
    assignments.map (·.2) ++ filter.toList ++ returning.map (·.1) ++ subqueries.flatMap Query.expressions ++
      WriteRules.expressions rules
  | .delete _ filter returning subqueries rules =>
    filter.toList ++ returning.map (·.1) ++ subqueries.flatMap Query.expressions ++ WriteRules.expressions rules
  | .drop _ rules => WriteRules.expressions rules
  | .query inner subqueries => inner.expressions ++ subqueries.flatMap Query.expressions
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .begin | .commit
  | .rollback | .prepareError _ | .setting .. => []

/-! The counters that a resolved statement reads (ADR 0024, D2): which of
{lit}`changes()`, {lit}`total_changes()` and {lit}`last_insert_rowid()` an expression of the
statement calls. The script run gives the statement the counters of the connection that it
reads and no others, so that a counter that the statement does not read cannot change its run. -/

/-- The kinds of counter that a statement reads, without repeats, in the order of
{lit}`changes()`, {lit}`total_changes()`, {lit}`last_insert_rowid()`: the kinds that one of the
expressions of the statement, of its subqueries and of its trigger programs calls
({name}`Statement.clockExpressions`). For example, an INSERT whose trigger program selects
{lit}`changes()` reads the kind {lean}`CounterKind.changes` only. -/
def Statement.counterReads (statement : Statement) : List CounterKind :=
  [CounterKind.changes, .totalChanges, .lastInsertRowid].filter fun kind =>
    statement.clockExpressions.any fun expression => expression.any (Expr.readsCounterHere kind)

end Resolved

/-! Identify an INSERT whose source can have alternative query results. -/

/-- Whether the statement is an INSERT from a query without rules, the one statement whose run can
have alternative executions ({name}`Resolved.Statement.insertSelect`). With rules (a trigger or an
enforced foreign key) the model describes the statement only for one production of the query. -/
def Resolved.Statement.fromQuery : Resolved.Statement → Bool
  | .insertSelect _ _ _ _ _ _ _ none => true
  | .insertSelect _ _ _ _ _ _ _ (some _) => false
  | .createView .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. | .begin
  | .commit | .rollback | .insert .. | .update .. | .upsert .. | .delete .. | .prepareError _ | .query .. | .setting .. => false

/-- Whether the statement is INSERT from a query ({lit}`INSERT INTO t SELECT ...`), the one syntax whose
resolved statement can be an INSERT from a query without rules. -/
def Syntax.Statement.isInsertSelect : Syntax.Statement → Bool
  | .insertSelect .. => true
  | .createView .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView ..
  | .dropIndex .. | .dropTrigger .. | .begin _ | .commit | .rollback | .insert .. | .update .. | .delete .. | .select ..
  | .pragma .. => false

end Belay.Sqlite.Model
