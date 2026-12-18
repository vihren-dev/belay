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
public import Belay.Sqlite.Model.Resolution.Select.CorrelatedQueryLaws
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Resolution.Select.FunctionCalls
public import Belay.Sqlite.Model.Resolution.Select.JoinUsing
public import Belay.Sqlite.Model.Resolution.Select.Operands
public import Belay.Sqlite.Model.Resolution.Select.QueryAffinity
public import Belay.Sqlite.Model.Resolution.Select.QueryBody
public import Belay.Sqlite.Model.Resolution.Select.ResultColumns
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
public import Belay.Sqlite.Model.Resolution.Select.Sources
public import Belay.Sqlite.Model.Resolution.Select.Subqueries
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
import Belay.Sqlite.Model.Resolution.Select.SubquerySelectionLaws
import all Belay.Sqlite.Model.Resolution.Scope.Bindings
import all Belay.Sqlite.Model.Resolution.Select.Aggregates
import all Belay.Sqlite.Model.Resolution.Select.CompoundQueries
import all Belay.Sqlite.Model.Resolution.Select.CorrelatedQueryLaws
import all Belay.Sqlite.Model.Resolution.Select.DerivedColumns
import all Belay.Sqlite.Model.Resolution.Select.ExpressionResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.FunctionCalls
import all Belay.Sqlite.Model.Resolution.Select.Operands
import all Belay.Sqlite.Model.Resolution.Select.QueryBody
import all Belay.Sqlite.Model.Resolution.Select.ResultColumns
import all Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.Subqueries
import all Belay.Sqlite.Model.Resolution.Select.SubquerySelectionLaws

public section

set_option doc.verso true

/-! The resolution of a statement {lit}`SELECT p1, … FROM t WHERE c(q)` of one table with one correlated subquery
{lit}`q` of another table (task 20261027), as lemmas about {lit}`resolveStatement` for a catalog that has both tables.
The parts that depend on the names (the result columns, the condition and the columns of the subquery) are
hypotheses, as in {lit}`resolveStatement_selectOne_subquery`: the catalog is free, so a proof of a claim over every
database gives them from the columns that it assumes. -/

namespace Belay.Sqlite.Model

/-- For every statement {lit}`SELECT p1, … FROM t WHERE c(q)` of a table {lit}`t` with one subquery
{lit}`SELECT r1, … FROM u WHERE d` of a table {lit}`u`, with tables that the catalog of the state has at positions,
without table-function arguments and indexed queries, whose result columns call no aggregate and have no star issue,
and whose parts resolve (the result columns and the condition of the statement in the scope of {lit}`t` with the shape
of the subquery, the result columns and the condition of the subquery in the scope {name}`correlatedScope`, with the
width {lit}`outer` of a row of {lit}`t`, and no fallible call consumes an aggregate value), resolution gives the simple
query of the first source of {lit}`t` with the condition and result columns of the statement, and the one subquery: the
simple query of the first source of {lit}`u` with the width {lit}`outer`, its condition and its result columns. It
leaves the state as it is. The shape of the subquery is the one that the resolver gives ({lit}`shapeIs`). The table
references name no schema: neither is a {lit}`before.t` source. Proof sketch: {name}`resolveStatement_select_of_resolveSelect`
and {name}`resolveSelect_from_one_subquery`; the table {lit}`t` resolves by {name}`resolveSources_table`, the table
{lit}`u` after the cells of {lit}`t` by {name}`resolveSources_table_after`, the subquery body by
{name}`resolveQueryBody_simple_outer` and the body of the statement by {name}`resolveQueryBody_simple`. -/
theorem resolveStatement_selectFrom_subquery (context : ResolveContext) (state : ResolveState)
    (mainReference innerReference : Syntax.TableReference) (mainColumns innerColumns : List Syntax.ResultColumn)
    (mainFilter : Syntax.Expr) (innerFilter : Option Syntax.Expr) (position innerPosition outer : Nat)
    (table innerTable : CatalogTable)
    (mainNamed : mainReference.query = none) (mainSchema : mainReference.schema = none)
    (mainArguments : mainReference.arguments = none)
    (mainFound : state.catalog.findTable mainReference.table = some (position, table))
    (innerNamed : innerReference.query = none) (innerSchema : innerReference.schema = none)
    (innerArguments : innerReference.arguments = none)
    (innerFound : state.catalog.findTable innerReference.table = some (innerPosition, innerTable))
    (outerIs : table.columns.length = outer) (outerScope innerScope : Scope)
    (outerScopeIs : outerScope = tableScope state.catalog mainReference position table)
    (innerScopeIs : innerScope = tableScope state.catalog innerReference innerPosition innerTable)
    (mainPlain : (mainColumns.all fun
      | .expression value _ _ => value.aggregateCalls.isEmpty
      | .star | .sourceStar _ => true) = true)
    (innerPlain : (innerColumns.all fun
      | .expression value _ _ => value.aggregateCalls.isEmpty
      | .star | .sourceStar _ => true) = true)
    (mainNoStar : starIssue outerScope mainColumns = none)
    (innerNoStar : starIssue (correlatedScope outerScope
      innerScope outer) innerColumns = none)
    (innerResolved : List (List (Resolved.Output × String × Option Affinity))) (innerCondition : Option Resolved.Expr)
    (innerColumnsOk : resolveAll (resolveResultColumn context.profile.dqsDml
      (correlatedScope outerScope
        innerScope outer)
      { current := some 0, outer }) innerColumns = .ok innerResolved)
    (innerFilterOk : FilterResolves context.profile.dqsDml
      (correlatedScope outerScope
        innerScope outer)
      ((resultAliases (correlatedScope outerScope
        innerScope outer) innerColumns).filterMap id ++
        (resultAliases outerScope mainColumns).filterMap id)
      innerFilter innerCondition { current := some 0, outer })
    (innerNoFeed : (innerResolved.flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false)
    (shape : SubqueryShape)
    (shapeIs : shape = subqueryShape (correlatedScope outerScope
      innerScope outer) { current := some 0, outer }
      (Syntax.Subquery.mk innerColumns (some innerReference) [] innerFilter [] [] none none none none false none none)
      { Resolved.Query.simple [Resolved.QuerySource.first innerPosition] innerCondition
        (innerResolved.flatten.map (·.1)) (innerResolved.flatten.map (·.2.1)) with outer }
      (innerResolved.flatten.head?.bind (·.2.2)))
    (mainResolved : List (List (Resolved.Output × String × Option Affinity))) (mainCondition : Resolved.Expr)
    (mainColumnsOk : resolveAll (resolveResultColumn context.profile.dqsDml
      outerScope { later := [shape] }) mainColumns = .ok mainResolved)
    (mainFilterOk : FilterResolves context.profile.dqsDml outerScope
      ((resultAliases outerScope mainColumns).filterMap id)
      (some mainFilter) (some mainCondition) { later := [shape] })
    (mainNoFeed : (mainResolved.flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false) :
    resolveStatement context state (.select mainColumns (some mainReference) [] (some mainFilter) [] [] none none
        [Syntax.Subquery.mk innerColumns (some innerReference) [] innerFilter [] [] none none none none false none none]
        none false none) =
      .ok (.query (Resolved.Query.simple [Resolved.QuerySource.first position] (some mainCondition)
          (mainResolved.flatten.map (·.1)) (mainResolved.flatten.map (·.2.1)))
        [{ Resolved.Query.simple [Resolved.QuerySource.first innerPosition] innerCondition
          (innerResolved.flatten.map (·.1)) (innerResolved.flatten.map (·.2.1)) with outer }], state) := by
  subst outerIs outerScopeIs innerScopeIs
  unfold correlatedScope at innerNoStar innerColumnsOk innerFilterOk shapeIs
  have simpleMain : (Syntax.Subquery.mk mainColumns (some mainReference) [] (some mainFilter) [] [] none none none none
      false none none).Simple := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, mainPlain⟩
  have simpleInner : (Syntax.Subquery.mk innerColumns (some innerReference) [] innerFilter [] [] none none none none
      false none none).Simple := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, innerPlain⟩
  have innerBody := resolveQueryBody_simple_outer context.profile.dqsDml
    (Scope.enclose (tableScope state.catalog mainReference position table)
      ((tableScope state.catalog innerReference innerPosition innerTable).map fun source =>
        { source with offset := table.columns.length }))
    (some 0) [] table.columns.length ((resultAliases (tableScope state.catalog mainReference position table)
      mainColumns).filterMap id) _ _ simpleInner _ innerCondition _ innerColumnsOk innerFilterOk
    (resolvePendingSources_table _ _ innerPosition) innerNoFeed
  have mainBody := resolveQueryBody_simple context.profile.dqsDml (tableScope state.catalog mainReference position table)
    none [shape] [] _ _ simpleMain _ (some mainCondition) _ mainColumnsOk (by simpa using mainFilterOk)
    (resolvePendingSources_table _ _ position) mainNoFeed
  have innerSources := resolveSources_table_after state.catalog innerReference innerPosition innerTable
    table.columns.length innerNamed innerSchema innerArguments innerFound
  refine resolveStatement_select_of_resolveSelect context state
    (Syntax.Subquery.mk mainColumns (some mainReference) [] (some mainFilter) [] [] none none none none false none none)
    _ rfl rfl _ ?_
  refine resolveSelect_from_one_subquery context state.catalog
    (Syntax.Subquery.mk mainColumns (some mainReference) [] (some mainFilter) [] [] none none none none false none none)
    (Syntax.Subquery.mk innerColumns (some innerReference) [] innerFilter [] [] none none none none false none none)
    position rfl rfl rfl rfl rfl _
    (resolveSources_table state.catalog mainReference position table mainNamed mainSchema mainArguments mainFound
      (sourceExpansion state.catalog 8 _ none)) mainNoStar _ _
    (by rw [tableScope_columns_length state.catalog mainReference position table]; exact innerSources) innerNoStar
    { Resolved.Query.simple [Resolved.QuerySource.first innerPosition] innerCondition
      (innerResolved.flatten.map (·.1)) (innerResolved.flatten.map (·.2.1)) with outer := table.columns.length }
    (innerResolved.flatten.head?.bind (·.2.2)) ?_ shape ?_
    (Resolved.Query.simple [Resolved.QuerySource.first position] (some mainCondition)
      (mainResolved.flatten.map (·.1)) (mainResolved.flatten.map (·.2.1)))
    (mainResolved.flatten.head?.bind (·.2.2)) ?_ rfl
  · simpa [tableScope_columns_length] using innerBody
  · simpa [tableScope_columns_length] using shapeIs
  · simpa using mainBody

/-! The resolution of {lit}`SELECT p1, … FROM t WHERE x [NOT] IN (SELECT c FROM u)` (task 20261027): for a catalog
that has both tables, the statement resolves to two queries of one table each ({lit}`Resolved.Query.oneTable`), the
form that the query laws of {lit}`x IN` against {lit}`EXISTS` use. The parts that depend on the names (the result
columns, the probe {lit}`x` and the result column {lit}`c` of the subquery) are hypotheses: the catalog is free, so a
proof of a claim over every database gives them from the columns that it assumes. -/

/-- For every statement {lit}`SELECT p1, … FROM t WHERE x [NOT] IN (SELECT c FROM u)` of two tables that the catalog of
the state has at positions, without table-function arguments and indexed queries, where the result columns {lit}`p1, …`
call no aggregate, have no star issue, and resolve in the scope of {lit}`t` to scalar projections with names, the probe
{lit}`x` names no alias of a result column and resolves in the scope of {lit}`t` to an expression with an affinity, and
the one result column {lit}`c` of the subquery resolves in the scope {name}`correlatedScope` to a projection with an
affinity and a name, and no fallible call consumes an aggregate value, resolution gives two queries and leaves the state as it is:
* the statement is the query {name}`Resolved.Query.oneTable` of the table {lit}`t` with the width 0, the condition
  {lit}`IN` (or {lit}`NOT IN` when {lit}`negated`) of subquery 0 on the resolved probe, with the comparison affinity of
  the probe and the column ({name}`comparisonAffinity`) and the collation {name}`inCollation` of the probe and the shape of
  the subquery, and the projections of the result columns;
* the one subquery is the query of the table {lit}`u` with the width {lit}`outer` of a row of {lit}`t`, without condition
  and with the projection of {lit}`c`.

The shape of the subquery is the one that the resolver gives ({lit}`shapeIs`). The table references name no schema.
Proof sketch: {name}`resolveStatement_selectFrom_subquery` with the condition from {name}`resolveOperand_inQuery` and
{name}`SubqueryShapes.column_only`; the subquery has no condition, and its column does not name an aggregate. -/
theorem resolveStatement_selectFrom_inQuery (context : ResolveContext) (state : ResolveState)
    (mainReference innerReference : Syntax.TableReference) (mainColumns : List Syntax.ResultColumn)
    (probe innerValue : Syntax.Expr) (innerAlias : Option Identifier) (innerText : String) (negated : Bool)
    (position innerPosition outer : Nat) (table innerTable : CatalogTable) (outerScope innerScope : Scope)
    (mainNamed : mainReference.query = none) (mainSchema : mainReference.schema = none)
    (mainArguments : mainReference.arguments = none)
    (mainFound : state.catalog.findTable mainReference.table = some (position, table))
    (innerNamed : innerReference.query = none) (innerSchema : innerReference.schema = none)
    (innerArguments : innerReference.arguments = none)
    (innerFound : state.catalog.findTable innerReference.table = some (innerPosition, innerTable))
    (outerIs : table.columns.length = outer)
    (outerScopeIs : outerScope = tableScope state.catalog mainReference position table)
    (innerScopeIs : innerScope = tableScope state.catalog innerReference innerPosition innerTable)
    (mainPlain : (mainColumns.all fun
      | .expression value _ _ => value.aggregateCalls.isEmpty
      | .star | .sourceStar _ => true) = true)
    (innerPlain : innerValue.aggregateCalls.isEmpty = true)
    (mainNoStar : starIssue outerScope mainColumns = none)
    (projection : Resolved.Expr) (innerName : String) (columnAffinity : Option Affinity)
    (innerColumnOk : resolveAll (resolveResultColumn context.profile.dqsDml (correlatedScope outerScope innerScope outer)
      { current := some 0, outer }) [.expression innerValue innerAlias innerText] =
        .ok [[(.scalar projection, innerName, columnAffinity)]])
    (innerNoFeed : projection.any (fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false)
    (shape : SubqueryShape)
    (shapeIs : shape = subqueryShape (correlatedScope outerScope innerScope outer) { current := some 0, outer }
      (Syntax.Subquery.mk [.expression innerValue innerAlias innerText] (some innerReference) [] none [] [] none none
        none none false none none)
      (Resolved.Query.oneTable innerPosition outer none [projection] [innerName]) columnAffinity)
    (mainResolved : List (List (Resolved.Output × String × Option Affinity))) (mainProjections : List Resolved.Expr)
    (mainNames : List String) (probeExpression : Resolved.Expr) (probeAffinity : Option Affinity)
    (mainColumnsOk : resolveAll (resolveResultColumn context.profile.dqsDml outerScope { later := [shape] })
      mainColumns = .ok mainResolved)
    (mainOutputs : mainResolved.flatten.map (·.1) = mainProjections.map Resolved.Output.scalar)
    (mainOutputNames : mainResolved.flatten.map (·.2.1) = mainNames)
    (probeOk : resolveOperand context.profile.dqsDml outerScope { later := [shape] } true probe =
      .ok (probeExpression, probeAffinity))
    (probeNoAlias : namesAlias outerScope ((resultAliases outerScope mainColumns).filterMap id) probe = false)
    (mainNoFeed : (mainResolved.flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false) :
    resolveStatement context state (.select mainColumns (some mainReference) [] (some (.inQuery probe 0 negated)) [] []
        none none [Syntax.Subquery.mk [.expression innerValue innerAlias innerText] (some innerReference) [] none [] []
          none none none none false none none] none false none) =
      .ok (.query (Resolved.Query.oneTable position 0
          (some (.inQuery probeExpression 0 (comparisonAffinity probeAffinity columnAffinity)
            (inCollation outerScope probe shape) negated)) mainProjections mainNames)
        [Resolved.Query.oneTable innerPosition outer none [projection] [innerName]], state) := by
  have parentless : shape.parent = none := by subst shapeIs; rfl
  have single : shape.columns = 1 := by subst shapeIs; rfl
  have affinityIs : shape.affinity = columnAffinity := by subst shapeIs; rfl
  have filterOk : FilterResolves context.profile.dqsDml outerScope
      ((resultAliases outerScope mainColumns).filterMap id) (some (.inQuery probe 0 negated))
      (some (.inQuery probeExpression 0 (comparisonAffinity probeAffinity columnAffinity)
        (inCollation outerScope probe shape) negated)) { later := [shape] } :=
    FilterResolves.of_term (result := (.inQuery probeExpression 0 (comparisonAffinity probeAffinity columnAffinity)
      (inCollation outerScope probe shape) negated, none)) (by simpa [namesAlias] using probeNoAlias)
      (by rw [resolveOperand_inQuery, probeOk, SubqueryShapes.column_only parentless single]
          simp [Except.mapError, Bind.bind, Except.bind, affinityIs])
  have result := resolveStatement_selectFrom_subquery context state mainReference innerReference mainColumns
    [.expression innerValue innerAlias innerText] (.inQuery probe 0 negated) none position innerPosition outer table
    innerTable mainNamed mainSchema mainArguments mainFound innerNamed innerSchema innerArguments innerFound outerIs
    outerScope innerScope outerScopeIs innerScopeIs mainPlain (by simpa using innerPlain) mainNoStar (by simp [starIssue]) _ none innerColumnOk
    (FilterResolves.of_none _ _ _ _) (by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.filterMap_cons, List.filterMap_nil,
        List.any_cons, List.any_nil, Bool.or_false]
      exact innerNoFeed) shape shapeIs mainResolved _
    mainColumnsOk filterOk mainNoFeed
  rw [result, mainOutputs, mainOutputNames]
  rfl

/-! The resolution of {lit}`SELECT p1, … FROM t WHERE [NOT] EXISTS (SELECT 1 FROM u WHERE d)` (task 20261027): for a
catalog that has both tables, the statement resolves to two queries of one table each
({lit}`Resolved.Query.oneTable`), the form that the query laws of {lit}`NOT EXISTS` against {lit}`NOT IN` use. The
parts that depend on the names (the result columns and the condition {lit}`d` of the subquery, which reads the cells
of the row of {lit}`t`) are hypotheses: the catalog is free, so a proof of a claim over every database gives them from
the columns that it assumes. -/

/-- For every statement {lit}`SELECT p1, … FROM t WHERE c(EXISTS (SELECT 1 FROM u WHERE d))` of two tables that the
catalog of the state has at positions, without table-function arguments and indexed queries, where the result columns
{lit}`p1, …` call no aggregate, have no star issue and resolve in the scope of {lit}`t` to scalar projections with names,
the test {lit}`c` of subquery 0 resolves to the condition {lit}`mainCondition` for the shape of the subquery
({name}`FilterResolves`), and the condition {lit}`d` (or its absence) resolves in the scope {name}`correlatedScope` to
{lit}`innerCondition`, and no fallible call in a scalar result column consumes an aggregate value ({lit}`mainNoFeed`), resolution gives two queries and leaves the state as it is: the statement is the query
{lit}`Resolved.Query.oneTable` of the table {lit}`t` with the width 0, the condition {lit}`mainCondition` and the
projections of the result columns; the one subquery is the query of the table {lit}`u` with the width {lit}`outer` of a
row of {lit}`t`, the condition {lit}`innerCondition` and the literal one named {lit}`"1"`. The shape of the subquery is
the one that the resolver gives ({lit}`shapeIs`). The table references name no schema. Proof sketch:
{name}`resolveStatement_selectFrom_subquery` with the result column {lit}`1` ({name}`resolveColumns_one`). -/
theorem resolveStatement_selectFrom_existsTest (context : ResolveContext) (state : ResolveState)
    (mainReference innerReference : Syntax.TableReference) (mainColumns : List Syntax.ResultColumn)
    (mainFilter : Syntax.Expr) (innerFilter : Option Syntax.Expr)
    (position innerPosition outer : Nat) (table innerTable : CatalogTable) (outerScope innerScope : Scope)
    (mainNamed : mainReference.query = none) (mainSchema : mainReference.schema = none)
    (mainArguments : mainReference.arguments = none)
    (mainFound : state.catalog.findTable mainReference.table = some (position, table))
    (innerNamed : innerReference.query = none) (innerSchema : innerReference.schema = none)
    (innerArguments : innerReference.arguments = none)
    (innerFound : state.catalog.findTable innerReference.table = some (innerPosition, innerTable))
    (outerIs : table.columns.length = outer)
    (outerScopeIs : outerScope = tableScope state.catalog mainReference position table)
    (innerScopeIs : innerScope = tableScope state.catalog innerReference innerPosition innerTable)
    (mainPlain : (mainColumns.all fun
      | .expression value _ _ => value.aggregateCalls.isEmpty
      | .star | .sourceStar _ => true) = true)
    (mainNoStar : starIssue outerScope mainColumns = none) (innerCondition : Option Resolved.Expr)
    (innerFilterOk : FilterResolves context.profile.dqsDml (correlatedScope outerScope innerScope outer)
      ((resultAliases outerScope mainColumns).filterMap id) innerFilter innerCondition { current := some 0, outer })
    (shape : SubqueryShape)
    (shapeIs : shape = subqueryShape (correlatedScope outerScope innerScope outer) { current := some 0, outer }
      (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] (some innerReference) [] innerFilter [] [] none none
        none none false none none)
      (Resolved.Query.oneTable innerPosition outer innerCondition [.literal (.integer 1)] ["1"]) none)
    (mainResolved : List (List (Resolved.Output × String × Option Affinity))) (mainProjections : List Resolved.Expr)
    (mainNames : List String) (mainCondition : Resolved.Expr)
    (mainColumnsOk : resolveAll (resolveResultColumn context.profile.dqsDml outerScope { later := [shape] })
      mainColumns = .ok mainResolved)
    (mainOutputs : mainResolved.flatten.map (·.1) = mainProjections.map Resolved.Output.scalar)
    (mainOutputNames : mainResolved.flatten.map (·.2.1) = mainNames)
    (mainFilterOk : FilterResolves context.profile.dqsDml outerScope
      ((resultAliases outerScope mainColumns).filterMap id) (some mainFilter) (some mainCondition) { later := [shape] })
    (mainNoFeed : (mainResolved.flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false) :
    resolveStatement context state (.select mainColumns (some mainReference) [] (some mainFilter) [] [] none none
        [Syntax.Subquery.mk [.expression (.numeric "1") none "1"] (some innerReference) [] innerFilter [] [] none none
          none none false none none] none false none) =
      .ok (.query (Resolved.Query.oneTable position 0 (some mainCondition) mainProjections mainNames)
        [Resolved.Query.oneTable innerPosition outer innerCondition [.literal (.integer 1)] ["1"]], state) := by
  have result := resolveStatement_selectFrom_subquery context state mainReference innerReference mainColumns
    [.expression (.numeric "1") none "1"] mainFilter innerFilter position innerPosition outer table innerTable
    mainNamed mainSchema mainArguments mainFound innerNamed innerSchema innerArguments innerFound outerIs
    outerScope innerScope outerScopeIs innerScopeIs mainPlain rfl mainNoStar (by simp [starIssue])
    [[(.scalar (.literal (.integer 1)), "1", none)]] innerCondition
    (by subst outerScopeIs innerScopeIs; exact resolveColumns_one _ _ _)
    (by simpa [resultAliases] using innerFilterOk) (by simp [Resolved.Expr.any_step _ (.literal _), Resolved.Expr.isFallibleCall_step])
    shape shapeIs mainResolved mainCondition mainColumnsOk mainFilterOk mainNoFeed
  rw [result, mainOutputs, mainOutputNames]
  rfl

end Belay.Sqlite.Model
