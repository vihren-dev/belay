module

public import Belay.Sqlite.Model.Resolution.Select.CompoundQueries
public import Belay.Sqlite.Model.Resolution.Select.QueryBody
public import Belay.Sqlite.Model.Resolution.Select.ResultColumns
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
public import Belay.Sqlite.Model.Resolution.Select.SourceExpansion
public import Belay.Sqlite.Model.Resolution.Select.Sources
public import Belay.Sqlite.Model.Resolution.Select.Subqueries
import Belay.Sqlite.Model.Resolution.Scope.ScopeLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import Belay.Sqlite.Model.Resolution.Select.SourceExpansionLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Scope.Bindings
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.Aggregates
import all Belay.Sqlite.Model.Resolution.Select.CommonTables
import all Belay.Sqlite.Model.Resolution.Select.CompoundQueries
import all Belay.Sqlite.Model.Resolution.Select.FunctionCalls
import all Belay.Sqlite.Model.Resolution.Select.QueryBody
import all Belay.Sqlite.Model.Resolution.Select.SelectResolution
import all Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.SourceExpansion
import all Belay.Sqlite.Model.Resolution.Select.Sources
import all Belay.Sqlite.Model.Resolution.Select.Subqueries
import all Belay.Sqlite.Model.Resolution.Select.SyntaxExpressions

public section

set_option doc.verso true

/-! The inner source follows the outer columns in a correlated query. -/

namespace Belay.Sqlite.Model

/-- The scope of a subquery of one table inside a query of one table: the scope {lit}`outer` of the query around it,
one depth further out, followed by the scope {lit}`inner` of its own table, whose first cell is at {lit}`start`, the
number of cells of the query around it. It is the scope that {lit}`resolveSelect` gives the subquery, for the scopes of two
tables that the catalog has ({name}`tableScope`). -/
def correlatedScope (outer inner : Scope) (start : Nat) : Scope :=
  Scope.enclose outer (inner.map fun source => { source with offset := start })

/-- The scope of a table that the catalog has at a position has the columns of the table, so its width is the number of
columns. Proof sketch: the definitions compute ({name}`Scope.columns_singleAt`). -/
theorem tableScope_columns_length (catalog : Catalog) (reference : Syntax.TableReference) (position : Nat)
    (table : CatalogTable) : (tableScope catalog reference position table).columns.length = table.columns.length := by
  simp [tableScope, Scope.columns_singleAt]

/-! The resolution of the parts of a simple {lit}`SELECT` of one table that sits around or inside a correlated
subquery (task 20261027): the {lit}`FROM` clause of a table whose cells come after the cells of the query around it,
and the body of a simple query whose row starts with the cells of the query around it. These are the forms of the
subquery in {lit}`SELECT … FROM t WHERE x NOT IN (SELECT c FROM u)`. -/

/-- A {lit}`FROM` clause that names one table, with no table-function arguments and no joins, resolves when the
catalog has the table, also when its cells come after {lit}`start` cells of a query around it: it gives one inner source
on the catalog position of the table, and the scope of the table ({name}`tableScope`) with its first cell at
{lit}`start`. With {lit}`start = 0` it is {name}`resolveSources_table`. The source reference has no indexed query and
names no schema. Proof sketch: as for {name}`resolveSources_table`; the placement of the source sets its offset to
{lit}`start`. -/
theorem resolveSources_table_after (catalog : Catalog) (reference : Syntax.TableReference) (position : Nat)
    (table : CatalogTable) (start : Nat) (namedSource : reference.query = none) (current : reference.schema = none)
    (arguments : reference.arguments = none) (found : catalog.findTable reference.table = some (position, table))
    (queries : Nat → Except SourceIssue ScopeSource := fun _ => .error (.value (.restriction [] .subqueryHere)))
    (prefix_ : List Nat := []) :
    resolveSources catalog (some reference) [] start queries prefix_ =
      .ok ([{ item := .table position, kind := .inner, condition := .none }],
        (tableScope catalog reference position table).map fun source => { source with offset := start }) := by
  simp [resolveSources_some, resolveReference, resolveReferenceTraced, namedSource, current, arguments,
    resolveTableReferenceTraced, found, maximumJoinTables, Scope.place, mergeJoins, mergeJoinsTraced, traced_drop,
    resolveAll, resolveAllFrom, Bind.bind, Except.bind, Except.mapError, joinOperator, tableScope, Scope.singleAt]

/-- For every simple query ({name}`Syntax.Subquery.Simple`) as in {name}`resolveQueryBody_simple`, but resolved as the
subquery of a query whose row has {lit}`outer` cells (the field {lit}`outer` of {name}`SubqueryShapes`), the body resolves
to the same simple resolved query with that width of the outer row. Proof sketch: the proof of
{name}`resolveQueryBody_simple`; the width of the outer row only sets the field {lit}`outer` of the query, and it
decides nothing for a query without aggregate. -/
theorem resolveQueryBody_simple_outer (dqs : Bool) (scope : Scope) (current : Option Nat) (later : List SubqueryShape) (outer : Nat)
    (outerAliases : List Identifier) (pending : List PendingSource) (query : Syntax.Subquery)
    (simple : query.Simple) (resolved : List (List (Resolved.Output × String × Option Affinity)))
    (condition : Option Resolved.Expr) (sources : List Resolved.QuerySource)
    (columns : resolveAll (resolveResultColumn dqs scope { current, later, outer }) query.columns = .ok resolved)
    (filter : FilterResolves dqs scope ((resultAliases scope query.columns).filterMap id ++ outerAliases) query.filter condition { current, later, outer })
    (pendingOk : resolvePendingSources dqs scope pending = .ok sources)
    (noFeed : (resolved.flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false) :
    resolveQueryBody dqs scope { current, later, outer } outerAliases pending query =
      .ok ({ Resolved.Query.simple sources condition (resolved.flatten.map (·.1)) (resolved.flatten.map (·.2.1)) with outer },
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

/-! Resolve a SELECT without a table source around a single subquery. -/

/-- For every {lit}`SELECT` without {lit}`FROM`, joins and compound, with one subquery that has no parent
and no compound or WITH declaration, whose sources and body resolve, and whose own body resolves with the shape of that
subquery, and whose resolved expressions have no fallible call, resolution gives the statement's
query and the one resolved subquery, and leaves the catalog as it is. Proof sketch: unfold the resolver; the
statement's own scope is empty, so the scopes of the subquery are its own scope and the order of the
subqueries is the one subquery; the body of the subquery resolves as hypothesised and its shape is the one that the
statement's body reads; the check of fallible calls in a statement with a subquery passes because
the statement's expressions have none. -/
theorem resolveSelect_noFrom_one_subquery (context : ResolveContext) (catalog : Catalog) (main sub : Syntax.Subquery)
    (mainNoFrom : main.source = none) (mainNoJoins : main.joins = []) (mainNoCompound : main.compound = none)
    (mainNoStar : starIssue [] main.columns = none)
    (parentless : sub.parent = none) (subNoCompound : sub.compound = none)
    (ordinary : sub.commonTable = none)
    (pending : List PendingSource) (inner : Scope)
    (subSources : resolveSources catalog sub.source sub.joins = .ok (pending, inner))
    (subNoStar : starIssue inner sub.columns = none)
    (subQuery : Resolved.Query) (affinity : Option Affinity)
    (subBody : resolveQueryBody context.profile.dqsDml inner { current := some 0 }
      ((resultAliases [] main.columns).filterMap id) pending sub = .ok (subQuery, affinity))
    (shape : SubqueryShape) (shapeIs : shape = subqueryShape inner { current := some 0 } sub subQuery affinity)
    (mainQuery : Resolved.Query) (mainAffinity : Option Affinity)
    (mainBody : resolveQueryBody context.profile.dqsDml [] { later := [shape] } [] [] main = .ok (mainQuery, mainAffinity))
    (plain : mainQuery.expressions.all (!·.any Resolved.Expr.isFallibleCall) = true) :
    resolveSelect context catalog main [sub] = .ok (.query mainQuery [subQuery], catalog) := by
  have order : scopeOrder none [sub] 2 none = [0] := by
    simp [scopeOrder, parentless, compoundOf]
  have noFallible : (mainQuery.sources.isEmpty && mainQuery.expressions.any (·.any Resolved.Expr.isFallibleCall)) = false := by
    simp only [List.all_eq_true, Bool.not_eq_true'] at plain
    simp [List.any_eq_false.mpr fun expression member => by simpa using plain expression member]
  have noMain : resolveSources catalog none [] 0 (sourceExpansion catalog 8 [sub] none) = .ok ([], []) := rfl
  have unique : ([0] : List Nat).eraseDups = [0] := rfl
  have noSource : (subqueryShape inner { current := some 0 } sub subQuery affinity).source = none := rfl
  have subNoView := resolveSources_noView catalog sub.source sub.joins 0 _ [] pending inner subSources
  have noCopies : querySourceCopiesNeeded catalog main [sub] = false := by
    simpa [querySourceCopiesNeeded, Syntax.TableReference.namesStoredView, ordinary, mainNoFrom] using subNoView
  subst shapeIs
  unfold resolveSelect resolveSelectTraced resolveSelectDetailsTraced resolveSelectProjectTraced
  simp [prepareQuerySourcesTraced, resolveSourcesTraced_drop, resolveQueryBodyTraced_drop, traced_drop, noCopies, CommonTableCopies.recursionIssue, compoundColumnsIssue, noMain, mainNoFrom, mainNoJoins, mainNoCompound, mainNoStar, subqueryScopesTraced, order, subqueryScopeTraced,
    parentless, Scope.columns, Scope.enclose, subSources, subNoStar, resolveSubqueryBodiesTraced, subqueryBodyOrder, QueryScope.sourceIndexes, QueryScope.refreshTraced, Scope.refreshSources,
    unique, noSource, subNoCompound, subBody,
    mainBody, noFallible, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure, compoundOf]

/-! The resolution of a {lit}`SELECT` of one table with one correlated subquery (task 20261027): the statement
{lit}`SELECT e FROM t WHERE c(q)` where the subquery {lit}`q` has a table of its own and reads the cells of the row of
{lit}`t`. Resolution resolves the table {lit}`t` first. The scope of {lit}`q` encloses the scope of {lit}`t`, and the
table of {lit}`q` comes after the cells of {lit}`t`. As {lit}`resolveSelect_noFrom_one_subquery` does for a statement
without {lit}`FROM`, the lemma takes the resolutions of the parts as hypotheses, because the catalog is free. -/

/-- For every {lit}`SELECT` of one table (one source, no joins, no compound) with one subquery that has no parent, no
compound and no WITH declaration, whose table resolves to the scope {lit}`mainScope` and whose own sources resolve after
the cells of {lit}`mainScope`, whose result columns have no star issue in their scopes, whose subquery body resolves in the
scope that encloses {lit}`mainScope` with the width of the outer row, and whose own body resolves with the shape of that
subquery, resolution gives the query and the one resolved subquery, and leaves the catalog as it is. The query of the
statement has a source, so the check of fallible calls does not apply to it. Proof sketch: as for
{name}`resolveSelect_noFrom_one_subquery`, with a main scope that has cells: the width of the subquery is the number of
cells of {lit}`mainScope`; the refresh of the scopes does nothing because no shape has a derived source; the check of
fallible calls passes because the query has a source. -/
theorem resolveSelect_from_one_subquery (context : ResolveContext) (catalog : Catalog) (main sub : Syntax.Subquery)
    (position : Nat) (mainNoJoins : main.joins = []) (mainNoCompound : main.compound = none)
    (parentless : sub.parent = none) (subNoCompound : sub.compound = none) (ordinary : sub.commonTable = none)
    (mainScope : Scope)
    (mainSources : resolveSources catalog main.source main.joins 0 (sourceExpansion catalog 8 [sub] none) =
      .ok ([{ item := .table position, kind := .inner, condition := .none }], mainScope))
    (mainNoStar : starIssue mainScope main.columns = none)
    (subPending : List PendingSource) (subInner : Scope)
    (subSources : resolveSources catalog sub.source sub.joins mainScope.columns.length = .ok (subPending, subInner))
    (subNoStar : starIssue (Scope.enclose mainScope subInner) sub.columns = none)
    (subQuery : Resolved.Query) (affinity : Option Affinity)
    (subBody : resolveQueryBody context.profile.dqsDml (Scope.enclose mainScope subInner)
      { current := some 0, outer := mainScope.columns.length }
      ((resultAliases mainScope main.columns).filterMap id) subPending sub = .ok (subQuery, affinity))
    (shape : SubqueryShape) (shapeIs : shape = subqueryShape (Scope.enclose mainScope subInner)
      { current := some 0, outer := mainScope.columns.length } sub subQuery affinity)
    (mainQuery : Resolved.Query) (mainAffinity : Option Affinity)
    (mainBody : resolveQueryBody context.profile.dqsDml mainScope { later := [shape] } []
      [{ item := .table position, kind := .inner, condition := .none }] main = .ok (mainQuery, mainAffinity))
    (sourced : mainQuery.sources.isEmpty = false) :
    resolveSelect context catalog main [sub] = .ok (.query mainQuery [subQuery], catalog) := by
  have order : scopeOrder none [sub] 2 none = [0] := by
    simp [scopeOrder, parentless, compoundOf]
  have noFallible : (mainQuery.sources.isEmpty && mainQuery.expressions.any (·.any Resolved.Expr.isFallibleCall)) =
      false := by simp [sourced]
  have unique : ([0] : List Nat).eraseDups = [0] := rfl
  have noSource : (subqueryShape (Scope.enclose mainScope subInner) { current := some 0, outer := mainScope.columns.length }
      sub subQuery affinity).source = none := rfl
  have mainNoView := resolveSources_noView catalog main.source main.joins 0 _ [] _ mainScope mainSources
  have subNoView := resolveSources_noView catalog sub.source sub.joins _ _ [] subPending subInner subSources
  have noCopies : querySourceCopiesNeeded catalog main [sub] = false := by
    simp only [querySourceCopiesNeeded, ordinary, Option.isSome_none, List.any_cons, List.any_nil, Bool.or_false,
      Bool.false_or, Bool.or_eq_false_iff]
    exact ⟨mainNoView, subNoView⟩
  subst shapeIs
  simp only [mainNoJoins] at mainSources
  unfold resolveSelect resolveSelectTraced resolveSelectDetailsTraced resolveSelectProjectTraced
  simp [prepareQuerySourcesTraced, resolveSourcesTraced_drop, resolveQueryBodyTraced_drop, traced_drop, noCopies,
    CommonTableCopies.recursionIssue, compoundColumnsIssue, mainSources, mainNoJoins, mainNoCompound, mainNoStar,
    subqueryScopesTraced, order, subqueryScopeTraced, parentless, subSources, subNoStar, resolveSubqueryBodiesTraced,
    subqueryBodyOrder, QueryScope.sourceIndexes, QueryScope.refreshTraced, Scope.refreshSources, unique, noSource,
    subNoCompound, subBody, mainBody, noFallible, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure,
    compoundOf]

/-! The table query shared by correlated resolution and evaluation proofs. -/

namespace Resolved

/-- The simple subquery of one table at a position: its only source is the table, it has the optional {lit}`WHERE`
expression, and its result columns are the given expressions. The rows of the outer query have {lit}`outer` cells, and
they come first in a row of the subquery, so the cells of the table start at position {lit}`outer`. With the width
{lit}`outer = 0` it is a top-level query of one table. -/
def Query.oneTable (table outer : Nat) (condition : Option Expr) (projections : List Expr) (names : List String) :
    Query :=
  { Query.simple [QuerySource.first table] condition (projections.map .scalar) names with outer }

/-- The single table supplies the inner cells after the outer bindings.
Proof sketch: expand the constructor, keeping the simple query opaque. -/
theorem Query.oneTable_eq (table outer : Nat) (condition : Option Expr) (projections : List Expr)
    (names : List String) :
    Query.oneTable table outer condition projections names =
      { Query.simple [QuerySource.first table] condition (projections.map .scalar) names with outer } := by rfl

end Resolved

end Belay.Sqlite.Model
