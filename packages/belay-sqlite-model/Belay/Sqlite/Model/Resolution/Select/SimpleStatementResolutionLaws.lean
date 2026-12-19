module

import all Belay.Sqlite.Model.Resolution.Select.SimpleSelectLaws
import all Belay.Sqlite.Model.Resolution.Select.QueryBodyTraced
import Belay.Sqlite.Model.Resolution.Scope.TracedListLaws
import Belay.Sqlite.Model.Resolution.Select.SourceListFromArmsLaws
import all Belay.Sqlite.Model.Resolution.Select.Queries
import all Belay.Sqlite.Model.Resolution.Scope.TracedIssues
import all Belay.Sqlite.Model.Resolution.Scope.TracedList
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import all Belay.Sqlite.Model.Resolution.Write.StatementTraced
import Belay.Sqlite.Model.Resolution.Scope.SourceIssueLaws
import all Belay.Sqlite.Model.Resolution.Ddl.ResolveStatement
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.ResolveState
import all Belay.Sqlite.Model.Resolution.Scope.SourceIssue
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.CommonTableCopies
import all Belay.Sqlite.Model.Resolution.Select.QuerySourceExpansion
import all Belay.Sqlite.Model.Resolution.Select.SelectResolution
import all Belay.Sqlite.Model.Resolution.Select.SourceList
import all Belay.Sqlite.Model.Resolution.Select.SourceReference
import all Belay.Sqlite.Model.Resolution.Select.Sources
import all Belay.Sqlite.Model.Resolution.Select.TableReference
public import Belay.Sqlite.Model.Resolution.Ddl.ResolveStatement
public import Belay.Sqlite.Model.Resolution.Scope.CommonTableErrors
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.NameTraceTypes
public import Belay.Sqlite.Model.Resolution.Scope.PrepareErrors
public import Belay.Sqlite.Model.Resolution.Scope.ResolveAll
public import Belay.Sqlite.Model.Resolution.Scope.ResolveState
public import Belay.Sqlite.Model.Resolution.Scope.Resolved
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Scope
public import Belay.Sqlite.Model.Resolution.Scope.SourceIssue
public import Belay.Sqlite.Model.Resolution.Scope.StatementPrepareError
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Scope.ValueIssue
public import Belay.Sqlite.Model.Resolution.Scope.ViewErrors
public import Belay.Sqlite.Model.Resolution.Select.CompoundTerms
public import Belay.Sqlite.Model.Resolution.Select.ExprForms
public import Belay.Sqlite.Model.Resolution.Select.JoinMerge
public import Belay.Sqlite.Model.Resolution.Select.Queries
public import Belay.Sqlite.Model.Resolution.Select.QueryAffinity
public import Belay.Sqlite.Model.Resolution.Select.QueryAggregates
public import Belay.Sqlite.Model.Resolution.Select.ResultColumnTraced
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Select.SimpleQuery
public import Belay.Sqlite.Model.Resolution.Select.SimpleSelectLaws
public import Belay.Sqlite.Model.Resolution.Select.SourceList
public import Belay.Sqlite.Model.Resolution.Select.SourceReference
public import Belay.Sqlite.Model.Resolution.Select.SubqueryShapes
public import Belay.Sqlite.Model.Resolution.SourceKind
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram

public section

set_option doc.verso true

/-! The resolution of a simple {lit}`SELECT` statement as a statement (ADR 0017, S4): the
statement with the clauses of a simple query and no list of subqueries resolves to the query of
{name}`Belay.Sqlite.Model.resolveSelect_simple` and leaves the state as it is. The forms with one
table and without {lit}`FROM` give their sources. -/

namespace Belay.Sqlite.Model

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
  simp [resolveSelectDetailsTraced, prepareQuerySourcesTraced, querySourceCopiesNeeded,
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
