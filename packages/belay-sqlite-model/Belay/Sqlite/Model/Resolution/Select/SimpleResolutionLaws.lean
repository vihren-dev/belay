module

public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.NameTrace
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.Aggregates
public import Belay.Sqlite.Model.Resolution.Select.CompoundQueries
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Resolution.Select.FunctionCalls
public import Belay.Sqlite.Model.Resolution.Select.JoinUsing
public import Belay.Sqlite.Model.Resolution.Select.QueryAffinity
public import Belay.Sqlite.Model.Resolution.Select.QueryBody
public import Belay.Sqlite.Model.Resolution.Select.ResultColumns
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Select.Sources
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.Select.OperandLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import Belay.Sqlite.Model.Resolution.Select.SourceExpansionLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
import all Belay.Sqlite.Model.Resolution.Scope.Bindings
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.Aggregates
import all Belay.Sqlite.Model.Resolution.Select.CommonTables
import all Belay.Sqlite.Model.Resolution.Select.CompoundQueries
import all Belay.Sqlite.Model.Resolution.Select.FunctionCalls
import all Belay.Sqlite.Model.Resolution.Select.Functions
import all Belay.Sqlite.Model.Resolution.Select.Operands
import all Belay.Sqlite.Model.Resolution.Select.QueryBody
import all Belay.Sqlite.Model.Resolution.Select.ResultColumns
import all Belay.Sqlite.Model.Resolution.Select.SelectResolution
import all Belay.Sqlite.Model.Resolution.Select.SourceExpansion
import all Belay.Sqlite.Model.Resolution.Select.Sources
import all Belay.Sqlite.Model.Resolution.Select.Subqueries
import all Belay.Sqlite.Model.Resolution.Select.SyntaxExpressions
import all Belay.Sqlite.Model.Resolution.Write.Assignments

public section

set_option doc.verso true

/-! The resolution of a simple {lit}`SELECT` (ADR 0017, S4): a statement with one query, without
subqueries, joins, grouping, ordering, window, {lit}`HAVING`, {lit}`DISTINCT` and compound, and
with result columns that call no aggregate. Resolution turns it into the simple query
({name}`Belay.Sqlite.Model.Resolved.Query.simple`) of its resolved sources, result columns and
{lit}`WHERE` condition. The lemma takes the resolved parts as hypotheses, because the catalog is
free: a proof of a claim over every database gives them from the table that it assumes. -/

namespace Belay.Sqlite.Model

/-- A simple query in the syntax: no join, grouping, ordering, {lit}`LIMIT`, {lit}`OFFSET`,
{lit}`HAVING`, {lit}`DISTINCT` and compound, and no aggregate call in a result column. For
example, {lit}`SELECT 1 FROM t WHERE x = 0` is simple. -/
structure Syntax.Subquery.Simple (query : Syntax.Subquery) : Prop where
  /-- The query has no join. -/
  joins : query.joins = []
  /-- The query has no {lit}`GROUP BY`. -/
  groupBy : query.groupBy = []
  /-- The query has no {lit}`ORDER BY`. -/
  orderBy : query.orderBy = []
  /-- The query has no {lit}`LIMIT`. -/
  limit : query.limit = none
  /-- The query has no {lit}`OFFSET`. -/
  offset : query.offset = none
  /-- The query has no {lit}`HAVING`. -/
  having : query.having = none
  /-- The query is no {lit}`SELECT DISTINCT`. -/
  distinct : query.distinct = false
  /-- The query is no compound. -/
  compound : query.compound = none
  /-- No result column calls an aggregate. -/
  columns : (query.columns.all fun
    | .expression value _ _ => value.aggregateCalls.isEmpty
    | .star | .sourceStar _ => true) = true

/-- The {lit}`WHERE` condition of a query resolves to the resolved condition: there is none and no
resolved condition, or there is a term that names no alias of the result columns and resolves, as
a condition, to an expression, with the shapes of the subqueries that it names (by default, none). -/
def FilterResolves (dqs : Bool) (scope : Scope) (aliases : List Identifier) (filter : Option Syntax.Expr)
    (condition : Option Resolved.Expr) (shapes : SubqueryShapes := { later := [] }) : Prop :=
  (filter = none ∧ condition = none) ∨
    ∃ (term : Syntax.Expr) (expression : Resolved.Expr) (affinity : Option Affinity),
      filter = some term ∧ condition = some expression ∧ namesAlias scope aliases term = false ∧
        resolveOperand dqs scope shapes true term = .ok (expression, affinity)

/-- For every statement with a single query, without joins, subqueries and compound, whose sources
resolve, whose result columns hold no {lit}`*` that SQLite refuses, and whose body resolves to a
query, resolution gives that query and no subquery, and leaves the catalog as it is. Proof sketch:
unfold the resolver; without subqueries it has no scope, no subquery body and no check of
fallible calls to make, so only the sources, the star check and the body remain. -/
theorem resolveSelect_no_subqueries (context : ResolveContext) (catalog : Catalog) (query : Syntax.Subquery)
    (q : Resolved.Query) (affinity : Option Affinity) (pending : List PendingSource) (scope : Scope)
    (noCompound : query.compound = none) (noJoins : query.joins = [])
    (sourcesOk : resolveSources catalog query.source [] = .ok (pending, scope))
    (noStar : starIssue scope query.columns = none)
    (body : resolveQueryBody context.profile.dqsDml scope { later := [] } [] pending query = .ok (q, affinity)) :
    resolveSelect context catalog query [] = .ok (.query q [], catalog) := by
  have noSources : sourceExpansion catalog 8 [] none =
      (fun _ => .error (.value (.restriction [] .subqueryHere))) := by funext index; rfl
  have noCopies := querySourceCopiesNeeded_nil catalog query pending scope (by simpa [noJoins] using sourcesOk)
  unfold resolveSelect resolveSelectTraced resolveSelectDetailsTraced resolveSelectProjectTraced
  simp only [prepareQuerySourcesTraced, noCopies, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, traced_drop]
  simp [noSources, resolveSourcesTraced_drop, resolveQueryBodyTraced_drop, traced_drop, CommonTableCopies.recursionIssue, noJoins, sourcesOk, subqueryScopesTraced, scopeOrder, resolveSubqueryBodiesTraced, subqueryBodyOrder, QueryScope.refreshTraced, Scope.refreshSources, noStar, noCompound, body, Bind.bind,
    Except.mapError, Pure.pure, Except.pure]

/-- For every simple query ({name}`Syntax.Subquery.Simple`) whose pending sources, result columns and
{lit}`WHERE` condition resolve, and in which no fallible call in a scalar result column has an aggregate value
below it (the hypothesis {lit}`noFeed`), the body resolves to the simple resolved query of its sources, columns and condition, with the names of the
columns and the affinity of the first one. Proof sketch: unfold the resolver and rewrite its
aggregate flag and its aggregate calls, which are none for a simple query, then follow its steps
with the hypotheses; the clauses that a simple query lacks resolve to their empty forms. -/
theorem resolveQueryBody_simple (dqs : Bool) (scope : Scope) (current : Option Nat) (later : List SubqueryShape)
    (outerAliases : List Identifier) (pending : List PendingSource) (query : Syntax.Subquery)
    (simple : query.Simple) (resolved : List (List (Resolved.Output × String × Option Affinity)))
    (condition : Option Resolved.Expr) (sources : List Resolved.QuerySource)
    (columns : resolveAll (resolveResultColumn dqs scope { current, later }) query.columns = .ok resolved)
    (filter : FilterResolves dqs scope ((resultAliases scope query.columns).filterMap id ++ outerAliases) query.filter condition { current, later })
    (pendingOk : resolvePendingSources dqs scope pending = .ok sources)
    (noFeed : (resolved.flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false) :
    resolveQueryBody dqs scope { current, later } outerAliases pending query =
      .ok (Resolved.Query.simple sources condition (resolved.flatten.map (·.1)) (resolved.flatten.map (·.2.1)),
           resolved.flatten.head?.bind (·.2.2)) := by
  unfold Resolved.Query.simple
  obtain ⟨noJoins, noGroup, noOrder, noLimit, noOffset, noHaving, notDistinct, -, noAggregate⟩ := simple
  have columnFree : ∀ value alias text, Syntax.ResultColumn.expression value alias text ∈ query.columns →
      value.aggregateCalls = [] := fun value alias text member => by
    simp only [List.all_eq_true] at noAggregate
    simpa [List.isEmpty_iff] using noAggregate _ member
  have noCalls : ∀ g : Syntax.ResultColumn → List Syntax.Expr,
      (∀ value alias text, Syntax.ResultColumn.expression value alias text ∈ query.columns →
        g (.expression value alias text) = []) → g .star = [] → (∀ source, g (.sourceStar source) = []) →
      query.columns.flatMap g = [] := fun g expression star sourceStar =>
    List.flatMap_eq_nil_iff.mpr fun column member => by
      cases column with
      | star => exact star
      | sourceStar source => exact sourceStar source
      | expression value alias text => exact expression value alias text member
  have notAggregate : ∀ g : Syntax.ResultColumn → Bool,
      (∀ value alias text, Syntax.ResultColumn.expression value alias text ∈ query.columns →
        g (.expression value alias text) = false) → g .star = false → (∀ source, g (.sourceStar source) = false) →
      query.columns.any g = false := fun g expression star sourceStar =>
    List.any_eq_false.mpr fun column member => by
      cases column with
      | star => simp [star]
      | sourceStar source => simp [sourceStar source]
      | expression value alias text => simp [expression value alias text member]
  have distinctNil : Syntax.Expr.distinctList [] = [] := rfl
  rw [resolveQueryBody_arm]
  simp only [aliasJoinItem?, noJoins, List.zipIdx_nil, List.find?_nil, Option.map_none, noGroup, noOrder, noLimit, noOffset, noHaving, notDistinct]
  rw [notAggregate _ ?flagColumn rfl (fun _ => rfl)]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.or_false, Bool.false_and, Option.toList_none, List.flatMap_nil,
    List.append_nil, ite_false, Bool.false_eq_true]
  rw [noCalls _ ?callColumn rfl (fun _ => rfl)]
  simp only [distinctNil]
  simp only [columns, pendingOk]
  rcases filter with ⟨found, rfl⟩ | ⟨term, expression, affinity, found, rfl, names, resolves⟩
  · simp [resolveAll, resolveAllFrom, windowValue, windowSkipsFailure, Bind.bind, Except.bind, pure, Except.pure, found]
    refine (ite_eq_right_of_eq_false _ _ (eq_false fun feed => ?_)).trans rfl
    rw [List.append_nil, List.append_nil] at feed
    exact absurd (feed.symm.trans noFeed) (by simp)
  · simp [resolveAll, resolveAllFrom, windowValue, windowSkipsFailure, Bind.bind, Except.bind, pure, Except.pure, found,
      names, resolves, Model.condition]
    refine (ite_eq_right_of_eq_false _ _ (eq_false fun feed => ?_)).trans rfl
    rw [List.append_nil, List.append_nil] at feed
    exact absurd (feed.symm.trans noFeed) (by simp)
  case flagColumn => intro value alias text member; simp [columnFree value alias text member]
  case callColumn => intro value alias text member; simp [columnFree value alias text member]

/-- For every simple statement ({name}`Syntax.Subquery.Simple`) without subqueries, whose sources resolve,
whose result columns have no star issue ({name}`starIssue`) and resolve, whose {lit}`WHERE` condition resolves
as {name}`FilterResolves` says (the condition is absent, or it names no alias of a result column and its operand
resolves), whose pending sources resolve, and in which no fallible call in a scalar result column has an
aggregate value below it, resolution gives the simple resolved query of those parts, with no subquery, and
leaves the catalog as it is. Proof sketch:
{name}`resolveSelect_no_subqueries` with {name}`resolveQueryBody_simple`. -/
theorem resolveSelect_simple (context : ResolveContext) (catalog : Catalog) (query : Syntax.Subquery)
    (simple : query.Simple) (pending : List PendingSource) (scope : Scope)
    (resolved : List (List (Resolved.Output × String × Option Affinity))) (condition : Option Resolved.Expr)
    (sources : List Resolved.QuerySource)
    (sourcesOk : resolveSources catalog query.source [] = .ok (pending, scope))
    (noStar : starIssue scope query.columns = none)
    (columns : resolveAll (resolveResultColumn context.profile.dqsDml scope { later := [] }) query.columns = .ok resolved)
    (filter : FilterResolves context.profile.dqsDml scope ((resultAliases scope query.columns).filterMap id) query.filter
      condition)
    (pendingOk : resolvePendingSources context.profile.dqsDml scope pending = .ok sources)
    (noFeed : (resolved.flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false) :
    resolveSelect context catalog query [] =
      .ok (.query (Resolved.Query.simple sources condition (resolved.flatten.map (·.1)) (resolved.flatten.map (·.2.1))) [],
        catalog) :=
  resolveSelect_no_subqueries context catalog query _ _ pending scope simple.compound simple.joins sourcesOk noStar
    (resolveQueryBody_simple context.profile.dqsDml scope none [] [] pending query simple resolved condition sources
      columns (by simpa using filter) pendingOk noFeed)

/-- For every SELECT without subqueries, joins or compound, if its sources resolve, its result
columns have no star issue, and its body reports a prepare error, the SELECT reports that error
and leaves the catalog unchanged. This includes a missing column in any body clause.
Proof sketch: the source and star checks pass; the body error passes through the common resolver. -/
theorem resolveSelect_no_subqueries_prepareError (context : ResolveContext) (catalog : Catalog)
    (query : Syntax.Subquery) (pending : List PendingSource) (scope : Scope) (error : ExprError)
    (noCompound : query.compound = none) (noJoins : query.joins = [])
    (sourcesOk : resolveSources catalog query.source [] = .ok (pending, scope))
    (noStar : starIssue scope query.columns = none)
    (body : resolveQueryBody context.profile.dqsDml scope { later := [] } [] pending query = .error (.prepare error)) :
    resolveSelect context catalog query [] = .ok (.prepareError (.expression error), catalog) := by
  have noSources : sourceExpansion catalog 8 [] none =
      (fun _ => .error (.value (.restriction [] .subqueryHere))) := by funext index; rfl
  have noCopies := querySourceCopiesNeeded_nil catalog query pending scope (by simpa [noJoins] using sourcesOk)
  unfold resolveSelect resolveSelectTraced resolveSelectDetailsTraced resolveSelectProjectTraced
  simp only [prepareQuerySourcesTraced, noCopies, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, traced_drop]
  simp [noSources, resolveSourcesTraced_drop, resolveQueryBodyTraced_drop, traced_drop, noJoins, sourcesOk, subqueryScopesTraced, scopeOrder, resolveSubqueryBodiesTraced, subqueryBodyOrder, QueryScope.refreshTraced, Scope.refreshSources, noStar, noCompound, body,
    issueResolution, prepareError, CommonTableCopies.originalIssue, Bind.bind, Except.mapError, Pure.pure, Except.pure]

/-! The resolution of the {lit}`FROM` clause of a query of one table and of the literal result column
{lit}`1` (ADR 0017, S4), as lemmas about {lit}`resolveSources`, {lit}`resolvePendingSources` and
{lit}`resolveColumns_one` for a catalog that has the table: the scope of the table, the one source on its
catalog position, and the resolved column. The catalog may be any catalog. -/

/-- The scope of a query of one table that the catalog has at a position: one source with the alias
of the reference, or else the name that the catalog gives the table, the columns of the table, whether it
has a rowid, and the catalog position that it was read from. -/
def tableScope (catalog : Catalog) (reference : Syntax.TableReference) (position : Nat) (table : CatalogTable) : Scope :=
  Scope.singleAt (some position) (reference.alias.getD ((catalog[position]?.map (·.name)).getD reference.table))
    table.columns (!table.withoutRowid) reference.alias.isSome

/-- A {lit}`FROM` clause that names one table, with no table-function arguments and no joins, resolves
when the catalog has the table: it gives one inner source on the catalog position of the table, and one
scope of the table ({name}`tableScope`). The catalog may be any catalog.

The source reference has no indexed query. The result holds for every derived-source callback
and diagnostic prefix; neither is read on this successful named-table path. Leave both at their defaults
for a query without derived sources.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch: unfold {name}`resolveSources` and the table lookup, and rewrite with the hypotheses. -/
theorem resolveSources_table (catalog : Catalog) (reference : Syntax.TableReference) (position : Nat) (table : CatalogTable)
    (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none) (found : catalog.findTable reference.table = some (position, table))
    (queries : Nat → Except SourceIssue ScopeSource := fun _ => .error (.value (.restriction [] .subqueryHere)))
    (prefix_ : List Nat := []) :
    resolveSources catalog (some reference) [] 0 queries prefix_ = .ok ([{ item := .table position, kind := .inner, condition := .none }],
      tableScope catalog reference position table) := by
  simp [resolveSources_some, resolveReference, resolveReferenceTraced, namedSource, current, arguments, resolveTableReferenceTraced, found, maximumJoinTables, Scope.place, mergeJoins, mergeJoinsTraced, traced_drop, resolveAll, resolveAllFrom, Bind.bind, Except.bind, Except.mapError, joinOperator, tableScope, Scope.singleAt]

/-- No pending source resolves to no source, for any scope and quote setting. Proof sketch: there is no
condition and no argument to resolve. -/
theorem resolvePendingSources_nil (dqs : Bool) (scope : Scope) : resolvePendingSources dqs scope [] = .ok [] := by
  simp [resolvePendingSources_arm, resolveAll, resolveAllFrom, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The one inner source without a condition, which {name}`resolveSources_table` gives, resolves to the
first source of the table, {name}`Resolved.QuerySource.first`, for any scope and quote setting.

Proof sketch: unfold the resolver and the join condition check; there is no condition to resolve. -/
theorem resolvePendingSources_table (dqs : Bool) (scope : Scope) (position : Nat) :
    resolvePendingSources dqs scope [{ item := .table position, kind := .inner, condition := .none }] =
      .ok [Resolved.QuerySource.first position] := by
  simp [resolvePendingSources_arm, resolveJoinCondition_none, resolveAll, resolveAllFrom, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Resolved.QuerySource.first_eq]

/-- The result column {lit}`1` resolves, in any scope and with any shapes of subqueries, to the integer
literal one with the name {lit}`"1"` and no affinity.

Proof sketch: unfold the resolver; a numeric literal needs no scope. -/
theorem resolveColumns_one (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) :
    resolveAll (resolveResultColumn dqs scope shapes) [.expression (.numeric "1") none "1"] =
      .ok [[(.scalar (.literal (.integer 1)), "1", none)]] := by
  simp [resolveAll, resolveAllFrom, resolveResultColumn_expression, resolveOperand_arm_numeric_literal, queryNumeric, numericValue_one, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

/-! The resolution of a simple {lit}`SELECT` statement as a statement (ADR 0017, S4): the
statement with the clauses of a simple query and no list of subqueries resolves to the query of
{name}`Belay.Sqlite.Model.resolveSelect_simple` and leaves the state as it is. The forms with one
table and without {lit}`FROM` give their sources. -/

/-- For every simple query ({name}`Syntax.Subquery.Simple`) without parent, whose parts resolve as
in {name}`resolveSelect_simple`, the statement of its clauses with an empty list of subqueries
resolves to the simple resolved query of those parts, with no subquery, and leaves the state as it
is. Proof sketch: the statement builds the query from its clauses, and {name}`resolveSelect_simple`
gives its resolution; the catalog of the result is the catalog of the state. -/
theorem resolveStatement_select_simple (context : ResolveContext) (state : ResolveState) (query : Syntax.Subquery)
    (simple : query.Simple) (_parent : query.parent = none) (pending : List PendingSource) (scope : Scope)
    (resolved : List (List (Resolved.Output × String × Option Affinity))) (condition : Option Resolved.Expr)
    (sources : List Resolved.QuerySource)
    (sourcesOk : resolveSources state.catalog query.source [] = .ok (pending, scope))
    (noStar : starIssue scope query.columns = none)
    (columns : resolveAll (resolveResultColumn context.profile.dqsDml scope { later := [] }) query.columns = .ok resolved)
    (filter : FilterResolves context.profile.dqsDml scope ((resultAliases scope query.columns).filterMap id) query.filter
      condition)
    (pendingOk : resolvePendingSources context.profile.dqsDml scope pending = .ok sources)
    (noFeed : (resolved.flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false) :
    resolveStatement context state (.select query.columns query.source query.joins query.filter query.groupBy
        query.orderBy query.limit query.offset [] query.having query.distinct query.compound) =
      .ok (.query (Resolved.Query.simple sources condition (resolved.flatten.map (·.1)) (resolved.flatten.map (·.2.1))) [],
        state) := by
  change state.withCatalog (resolveSelect context state.catalog
    {query with parent := none, commonTable := none} []) = _
  rw [resolveSelect_simple context state.catalog {query with parent := none, commonTable := none}
    ⟨simple.joins, simple.groupBy, simple.orderBy, simple.limit, simple.offset,
      simple.having, simple.distinct, simple.compound, simple.columns⟩
    pending scope resolved condition sources sourcesOk noStar columns filter pendingOk noFeed]
  rfl

/-- For every {lit}`SELECT` of one table (no joins, no table-function arguments), whose table the
catalog has neither as a table nor as a view and whose name is neither a table of SQLite itself ({name}`reservedName`) nor a
table-valued function ({name}`eponymousName`), the statement resolves to the prepare error
{lit}`no such table`, for any clauses after {lit}`FROM`, and leaves the state as it is. The source reference has no indexed query.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch:
the lookup of the first table fails with that error, which the resolver of the statement turns
into the prepare error. -/
theorem resolveStatement_select_missing_table (context : ResolveContext) (state : ResolveState) (query : Syntax.Subquery)
    (reference : Syntax.TableReference) (source : query.source = some reference) (noJoins : query.joins = [])
    (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none) (missing : state.catalog.findTable reference.table = none)
    (notView : state.catalog.findView reference.table = none)
    (notReserved : reservedName reference.table = false) (notFunction : eponymousName reference.table = false) :
    resolveStatement context state (.select query.columns query.source query.joins query.filter query.groupBy
        query.orderBy query.limit query.offset [] query.having query.distinct query.compound) =
      .ok (.prepareError (.noSuchTable reference.table), state) := by
  have unfolded : resolveStatement context state (.select query.columns query.source query.joins query.filter
      query.groupBy query.orderBy query.limit query.offset [] query.having query.distinct query.compound) =
      state.withCatalog (resolveSelect context state.catalog { query with parent := none, commonTable := none } []) := rfl
  rw [unfolded]
  unfold resolveSelect resolveSelectTraced
  simp [resolveSelectDetailsTraced, resolveSelectProjectTraced, prepareQuerySourcesTraced, querySourceCopiesNeeded,
    Syntax.TableReference.namesStoredView, CommonTableCopies.originalIssue, source, noJoins,
    resolveSourcesTraced_drop, resolveSources_some, resolveReference, resolveReferenceTraced,
    namedSource, current, arguments, resolveTableReferenceTraced, traced_drop, missing, notView,
    notReserved, notFunction, Except.mapError, SourceIssue.under, maximumJoinTables, prepareError,
    ResolveState.withCatalog, Bind.bind, Except.bind, Except.map]

/-- For every SELECT without subqueries, joins, compound or a parent, whose sources resolve,
whose result columns pass the star check, and whose body reports a prepare error, the statement
resolves to that error and leaves the whole resolution state unchanged.
Proof sketch: lift {name}`resolveSelect_no_subqueries_prepareError` through the state wrapper. -/
theorem resolveStatement_select_body_prepareError (context : ResolveContext) (state : ResolveState)
    (query : Syntax.Subquery) (pending : List PendingSource) (scope : Scope) (error : ExprError)
    (_parent : query.parent = none) (noCompound : query.compound = none) (noJoins : query.joins = [])
    (sourcesOk : resolveSources state.catalog query.source [] = .ok (pending, scope))
    (noStar : starIssue scope query.columns = none)
    (body : resolveQueryBody context.profile.dqsDml scope { later := [] } [] pending query = .error (.prepare error)) :
    resolveStatement context state (.select query.columns query.source query.joins query.filter query.groupBy
      query.orderBy query.limit query.offset [] query.having query.distinct query.compound) =
      .ok (.prepareError (.expression error), state) := by
  change state.withCatalog (resolveSelect context state.catalog
    {query with parent := none, commonTable := none} []) = _
  rw [resolveSelect_no_subqueries_prepareError context state.catalog
    {query with parent := none, commonTable := none} pending scope error
    noCompound noJoins sourcesOk noStar body]
  rfl

end Belay.Sqlite.Model
