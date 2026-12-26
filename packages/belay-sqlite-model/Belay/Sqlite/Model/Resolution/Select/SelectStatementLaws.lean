module

public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
public import Belay.Sqlite.Model.Resolution.Ddl.TableInfoLaws
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
import Belay.Sqlite.Model.Forms.FormLaws
import all Belay.Sqlite.Model.Resolution.Ddl.StatementArmsLaws
import all Belay.Sqlite.Model.Resolution.Ddl.TableInfoLaws
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.ColumnResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.ExpressionResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.SelectResolution
import all Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws

public section

set_option doc.verso true

/-! Preparing a SELECT preserves the catalog and transaction state. -/

namespace Belay.Sqlite.Model

/-- For every successful resolution of a {lit}`SELECT`, the catalog is unchanged and the
resolved statement applied to the input catalog gives the input catalog again
({lit}`Resolved.Statement.applyCatalog`); the statement is not transaction control.
Proof sketch: every branch of the resolver returns the input catalog and a query or a
prepare error. -/
theorem resolveSelect_same (context : ResolveContext) (catalog after : Catalog)
    (query : Syntax.Subquery) (subqueries : List Syntax.Subquery) (statement : Resolved.Statement)
    {env : ReadEnvironment}
    (ok : resolveSelect context catalog query subqueries none env = .ok (statement, after)) :
    after = catalog ∧ statement.applyCatalog catalog = catalog ∧ statement.isControl = false := by
  unfold resolveSelect resolveSelectTraced at ok
  dsimp only [Traced.drop] at ok
  simp only [prepareError, issueResolution] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl, rfl⟩) | (cases ok)

/-! A SELECT resolves to a query or a prepare error. -/

/-- For every successful resolution of a SELECT: the resolved statement is a query or a prepare
error. Proof sketch: every successful branch of the resolver returns one of the two
({name}`resolveSelect_same` reads the same branches). -/
theorem resolveSelect_shape (context : ResolveContext) (catalog after : Catalog)
    (query : Syntax.Subquery) (subqueries : List Syntax.Subquery) (statement : Resolved.Statement)
    (ok : resolveSelect context catalog query subqueries = .ok (statement, after)) :
    (∃ resolvedQuery resolvedSubqueries, statement = .query resolvedQuery resolvedSubqueries) ∨
      ∃ error, statement = .prepareError error := by
  unfold resolveSelect resolveSelectTraced at ok
  dsimp only [Traced.drop] at ok
  simp only [prepareError, issueResolution] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact Or.inl ⟨_, _, rfl⟩)
    | (cases ok; exact Or.inr ⟨_, rfl⟩)
    | (cases ok)

/-! A resolved SELECT retains the statement state. -/

/-- For every resolution of a SELECT statement: the resolved statement is a query or a prepare
error, so it is no INSERT from a query. Proof sketch: the resolution of the statement is that of its
query ({name}`resolveSelect`), whose result has one of the two shapes ({name}`resolveSelect_shape`). -/
theorem resolveStatement_select_shape {context : ResolveContext} {state : ResolveState}
    {columns source joins filter groupBy orderBy limit offset subqueries having distinct compound}
    {resolved : Resolved.Statement} {after : ResolveState}
    (found : resolveStatement context state
      (.select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound) =
      .ok (resolved, after)) :
    ∃ catalog, resolveSelect context state.catalog
      { columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none, having, distinct,
        compound } subqueries = .ok (resolved, catalog) ∧
      ((∃ query subqueries, resolved = .query query subqueries) ∨ ∃ error, resolved = .prepareError error) := by
  have selected : ∃ catalog, resolveSelect context state.catalog
      { columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none, having, distinct,
        compound } subqueries = .ok (resolved, catalog) := by
    simp only [statement_arms, ResolveState.withCatalog] at found
    cases resolution : resolveSelect context state.catalog
      { columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none, having, distinct,
        compound } subqueries with
    | error failure => rw [resolution] at found; simp [Except.map] at found
    | ok result =>
      obtain ⟨statement, catalog⟩ := result
      rw [resolution] at found
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, -⟩ := found
      exact ⟨catalog, rfl⟩
  obtain ⟨catalog, ok⟩ := selected
  exact ⟨catalog, ok, resolveSelect_shape _ _ _ _ _ _ ok⟩

/-! Extracting a SELECT and resolving it against a common catalog. -/

/-- The query and the list of subqueries of a {lit}`SELECT` statement, as
{name}`resolveStatement` gives them to the resolver; none for every other statement. -/
def Syntax.Statement.asQuery? : Syntax.Statement → Option (Syntax.Subquery × List Syntax.Subquery)
  | .select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound =>
    some ({ columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none, having, distinct, compound },
      subqueries)
  | .createTableAs .. | .createView .. | .createTable .. | .createIndex .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView ..
  | .dropIndex .. | .begin _ | .commit | .rollback | .insert .. | .insertSelect .. | .update .. | .delete .. | .pragma ..
  | .createTrigger .. | .dropTrigger .. => none

/-- For any SELECT, two states with the same catalog resolve it to the same statement or the
same restriction. Proof sketch: {name}`resolveStatement_select` uses only the catalog. -/
theorem select_resolution_of_same_catalog
    (ctx : ResolveContext) (stmt : Syntax.Statement)
    (sel : stmt.asQuery?.isSome = true) (a b : ResolveState)
    (same : a.catalog = b.catalog) :
    (resolveStatement ctx a stmt).map Prod.fst =
      (resolveStatement ctx b stmt).map Prod.fst := by
  cases stmt <;> try contradiction
  simp only [resolveStatement_select, ResolveState.withCatalog, same]
  cases resolveSelect ctx b.catalog _ _ <;> rfl

/-- The SELECT arm extracts the query and its subqueries. Other arms yield none.
Proof sketch: split on the syntax and compute each arm. -/
theorem Syntax.Statement.asQuery_eq (statement : Syntax.Statement) :
    statement.asQuery? = match statement with
  | .select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound =>
    some ({ columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none, having, distinct, compound },
      subqueries)
  | .createTableAs .. | .createView .. | .createTable .. | .createIndex .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView ..
  | .dropIndex .. | .begin _ | .commit | .rollback | .insert .. | .insertSelect .. | .update .. | .delete .. | .pragma ..
  | .createTrigger .. | .dropTrigger .. => none := by
  cases statement <;> rfl

/-! Recovering the SELECT clauses from a statement that represents a query. -/

/-- For every statement whose form {name}`Syntax.Statement.asQuery?` reads as a query, the
statement is a SELECT with some parts. Proof sketch: by the cases of the statement. -/
theorem Syntax.Statement.select_of_asQuery {statement : Syntax.Statement} (query : statement.asQuery?.isSome = true) :
    ∃ columns source joins filter groupBy orderBy limit offset subqueries having distinct compound,
      statement = .select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound := by
  cases statement <;> simp [Syntax.Statement.asQuery?] at query
  simp only [select.injEq]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! The query of a {lit}`SELECT` of one table, as a computation on a catalog. Its resolution depends on the
catalog only, so a check can compute it once on the catalog of a schema, and {lit}`readParts_resolves`
gives the resolution of the statement on every resolution state with that catalog. -/

/-- The resolved condition of an optional {lit}`WHERE` term in a scope, as {name}`FilterResolves` takes
it: {lit}`some none` without a term, {lit}`some (some condition)` for a term that names no alias and
resolves, and none otherwise. -/
def filterCondition (context : ResolveContext) (scope : Scope) (aliases : List Identifier) :
    Option Syntax.Expr → Option (Option Resolved.Expr)
  | none => some none
  | some term =>
    if namesAlias scope aliases term then none else
      match resolveOperand context.profile.dqsDml scope { later := [] } true term with
      | .ok (condition, _) => some (some condition)
      | .error _ => none

/-- For every scope, alias list, optional term and condition that {name}`filterCondition` gives, the term
resolves to the condition as {name}`FilterResolves` says. Proof sketch: the two cases of the term. -/
theorem filterCondition_resolves {context : ResolveContext} {scope : Scope} {aliases : List Identifier}
    {filter : Option Syntax.Expr}
    {condition : Option Resolved.Expr} (found : filterCondition context scope aliases filter = some condition) :
    FilterResolves context.profile.dqsDml scope aliases filter condition := by
  cases filter with
  | none =>
    cases found
    exact FilterResolves.of_none _ _ _ _
  | some term =>
    simp only [filterCondition] at found
    split at found
    · cases found
    · rename_i noAlias
      split at found
      · rename_i resolvedCondition affinity resolved
        cases found
        exact FilterResolves.of_term (result := (resolvedCondition, affinity)) (Bool.eq_false_iff.mpr noAlias) resolved
      · cases found

/-- Whether no fallible call of the resolved result columns reads an aggregate value, as
{name}`resolveStatement_select_table` requires. -/
def noFeed (resolved : List (List (Resolved.Output × String × Option Affinity))) : Bool :=
  !(resolved.flatten.filterMap fun (output, _) => match output with
    | .scalar expression => some expression
    | .aggregate _ => none).any (fun expression =>
      expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _))

/-- The query of a {lit}`SELECT` of one table on a catalog, from its result columns, its table and its
filter: the catalog position of the table, the resolved filter and the resolved result columns. None when
the table has a schema name, a subquery or table arguments, when a result column calls an aggregate, or
when the table, the columns or the filter do not resolve. -/
def tableReadParts (context : ResolveContext) (catalog : Catalog) (columns : List Syntax.ResultColumn)
    (reference : Syntax.TableReference)
    (filter : Option Syntax.Expr) : Option (Nat × Option Resolved.Expr × List Resolved.Output) :=
    if reference.query.isNone && reference.schema.isNone && reference.arguments.isNone &&
        columns.all (fun
          | .expression value _ _ => value.aggregateCalls.isEmpty
          | .star | .sourceStar _ => true) then
      match catalog.findTable reference.table with
      | none => none
      | some (position, table) =>
        let scope := tableScope catalog reference position table
        if (starIssue scope columns).isNone then
          match resolveAll (resolveResultColumn context.profile.dqsDml scope { later := [] }) columns with
          | .ok resolved =>
            if noFeed resolved then
              (filterCondition context scope ((resultAliases scope columns).filterMap id) filter).map
                fun condition => (position, condition, resolved.flatten.map (·.1))
            else none
          | .error _ => none
        else none
    else none

/-- The query of a one-table read on a catalog ({name}`tableReadParts`), for a {lit}`SELECT` of one table
without a join, grouping, ordering, a limit, a subquery, {lit}`HAVING`, {lit}`DISTINCT` or a compound. None
for every other statement. -/
def readParts (context : ResolveContext) (catalog : Catalog) :
    Syntax.Statement → Option (Nat × Option Resolved.Expr × List Resolved.Output)
  | .select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound =>
    match source, joins, groupBy, orderBy, limit, offset, subqueries, having, distinct, compound with
    | some reference, [], [], [], none, none, [], none, false, none =>
      tableReadParts context catalog columns reference filter
    | _, _, _, _, _, _, _, _, _, _ => none
  | .createTableAs .. | .createView .. | .createTable .. | .createIndex .. | .addColumn .. | .renameTable .. | .renameColumn ..
  | .dropColumn .. | .dropTable .. | .dropView .. | .dropIndex .. | .begin _ | .commit | .rollback | .insert ..
  | .insertSelect .. | .update .. | .delete .. | .pragma .. | .createTrigger .. | .dropTrigger .. => none

/-- For every resolution state and statement for which {name}`readParts` gives a query on the catalog of
the state, the statement resolves to the simple query of the table at that position with that filter and
those result columns, with some result names, no subquery and the state unchanged. Proof sketch: the
premises of {name}`resolveStatement_select_table` are the conditions that {name}`readParts` checks. -/
theorem readParts_resolves {context : ResolveContext} {state : ResolveState} {statement : Syntax.Statement}
    {position : Nat}
    {filter : Option Resolved.Expr} {columns : List Resolved.Output}
    (parts : readParts context state.catalog statement = some (position, filter, columns)) :
    ∃ names, resolveStatement context state statement = .ok (.query
      (Resolved.Query.simple [Resolved.QuerySource.first position] filter columns names) [], state) := by
  cases statement with
  | select resultColumns source joins written groupBy orderBy limit offset subqueries having distinct compound =>
  simp only [readParts] at parts
  split at parts
  · rename_i reference
    unfold tableReadParts at parts
    split at parts
    · rename_i shapeChecks
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at shapeChecks
      obtain ⟨⟨⟨noQuery, noSchema⟩, noArguments⟩, noAggregate⟩ := shapeChecks
      split at parts
      · cases parts
      · rename_i found_position table found
        dsimp only at parts
        split at parts
        · rename_i noStar
          split at parts
          · rename_i resolved columnsOk
            split at parts
            · rename_i fed
              cases condition : filterCondition context (tableScope state.catalog reference found_position table)
                  ((resultAliases (tableScope state.catalog reference found_position table) resultColumns).filterMap id)
                  written with
              | none => simp [condition] at parts
              | some resolvedFilter =>
                simp only [condition, Option.map_some, Option.some.injEq, Prod.mk.injEq] at parts
                obtain ⟨rfl, rfl, rfl⟩ := parts
                refine ⟨_, resolveStatement_select_table context state reference written found_position table
                  resolvedFilter resultColumns resolved noQuery noSchema noArguments found noAggregate
                  (Option.isNone_iff_eq_none.mp noStar) columnsOk (filterCondition_resolves condition) ?_⟩
                simp only [noFeed, Bool.not_eq_true'] at fed ⊢
                refine Eq.trans ?_ fed
                congr 1
            · cases parts
          · cases parts
        · cases parts
    · cases parts
  · cases parts
  | _ => simp [readParts] at parts

/-! The resolution of the source {lit}`pragma_table_info('t')` (ADR 0017, S4): when the catalog has no table or view of the
name of the function, the source resolves to the one pragma source with the rows of {lit}`Catalog.tableInfoRows` for the
table {lit}`t`, and the scope of its columns and its two hidden cells. -/

/-- For every statement {lit}`SELECT 1 FROM pragma_table_info('t') WHERE p` (or without {lit}`WHERE`) whose reference
is as in {name}`resolveSources_tableInfo` and whose condition resolves in the scope of the pragma
({name}`tableInfoScope`) to a condition ({name}`FilterResolves`), resolution gives the simple query of the pragma
source with the rows of {name}`resolveSources_tableInfo`, the literal one named {lit}`"1"`, and that condition, with no
subquery, and leaves the state as it is. The source reference has no indexed query.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch: {name}`resolveStatement_select_simple` with the source of
{name}`resolveSources_tableInfo`, the pending source of {name}`resolvePendingSources_pragma` and the column of
{name}`resolveColumns_one`; the only column is not a star and calls no aggregate. -/
theorem resolveStatement_select_one_tableInfo (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (argument : List UInt8) (rows : List (List Value)) (filter : Option Syntax.Expr)
    (condition : Option Resolved.Expr) (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = some [.string argument])
    (isFunction : reference.table.isKeyword (bytes! "pragma_table_info") = true)
    (notTable : state.catalog.findTable reference.table = none)
    (notView : state.catalog.findView reference.table = none)
    (info : state.catalog.tableInfoRows ⟨argument⟩ = some rows)
    (resolves : FilterResolves context.profile.dqsDml (tableInfoScope reference argument rows) [] filter condition) :
    resolveStatement context state (.select [.expression (.numeric "1") none "1"] (some reference) [] filter [] [] none
        none [] none false none) =
      .ok (.query (Resolved.Query.simple [Resolved.QuerySource.pragma (pragmaSource reference argument tableInfoNames rows).1]
        condition [.scalar (.literal (.integer 1))] ["1"]) [], state) := by
  have columns := resolveColumns_one context.profile.dqsDml (tableInfoScope reference argument rows) { later := [] }
  have simple : (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] (some reference) [] filter [] [] none none none
      none false none none).Simple :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have result := resolveStatement_select_simple context state
    (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] (some reference) [] filter [] [] none none none none false none none)
    simple rfl _ _ _ condition _ (resolveSources_tableInfo state.catalog reference argument rows namedSource current arguments isFunction notTable notView info)
    (by simp [starIssue]) columns (by simpa [resultAliases] using resolves)
    (resolvePendingSources_pragma context.profile.dqsDml _ _)
    (by simp [Resolved.Expr.any_step _ (.literal _), Resolved.Expr.isFallibleCall_step])
  simpa using result

/-! Ordinary queries resolve against the current catalog. -/

/-- For every context, catalogs, query and subqueries such that neither the query nor a subquery has a source
with a schema name, {name}`resolveTwoState` is {name}`resolveSelect` without an initial catalog, whatever the
initial catalog is. In plain words: if no source names a schema, the initial catalog is not used. Proof sketch:
the premise selects the ordinary branch of {name}`resolveTwoState`, and the branch is the right side. -/
theorem resolveTwoState_ordinary (context : ResolveContext) (initial current : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (plain : usesSchema query subqueries = false) :
    resolveTwoState context initial current query subqueries = resolveSelect context current query subqueries := by
  simp [resolveTwoState, plain]

/-! Reads of the initial database include each subquery of a statement. -/

/-- For every query and subqueries, if the statement {lit}`query subqueries` reads no initial database, then
neither does the query and neither does any subquery. Proof sketch: unfold {name}`Resolved.Statement.readsInitial`;
a disjunction that is false has two false sides, and a failed {lit}`any` has a false test for each member. -/
theorem Resolved.Statement.readsInitial_query {query : Resolved.Query} {subqueries : List Resolved.Query}
    (plain : (Resolved.Statement.query query subqueries).readsInitial = false) :
    query.readsInitial = false ∧ ∀ other ∈ subqueries, other.readsInitial = false := by
  simp only [Resolved.Statement.readsInitial, Bool.or_eq_false_iff, List.any_eq_false] at plain
  exact ⟨plain.1, fun other found => by simpa using plain.2 other found⟩

end Belay.Sqlite.Model
