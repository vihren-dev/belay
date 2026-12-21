module

public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.ColumnResolutionLaws
public import Belay.Sqlite.Model.Resolution.Select.Operands
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Resolution.Select.OperandLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import Lean.Meta.Tactic.Simp.RegisterCommand -- shake: keep (compile-time simp dependencies)
import all Belay.Sqlite.Model.Resolution.Scope.Bindings
import all Belay.Sqlite.Model.Resolution.Select.ColumnResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.CorrelatedQueryLaws
import all Belay.Sqlite.Model.Resolution.Select.DerivedColumns
import all Belay.Sqlite.Model.Resolution.Select.ExpressionResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.Operands
import all Belay.Sqlite.Model.Resolution.Select.QueryBody
import all Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.SourceExpansionLaws

public section

set_option doc.verso true

/-! The resolution of the subquery forms of a condition (ADR 0017, S4): {lit}`EXISTS (q)`,
{lit}`x IN (q)` and a scalar subquery {lit}`(q)`, which name a subquery that resolution resolved before
({name}`Belay.Sqlite.Model.SubqueryShapes`). A statement without {lit}`FROM` and with one
subquery has the shapes of that one subquery, which these laws read. -/

namespace Belay.Sqlite.Model

variable {dqs : Bool} {scope : Scope} {shapes : SubqueryShapes} {misuse : Bool}

/-- {lit}`EXISTS (q)` resolves to the test of the subquery, without affinity, when the shapes know the
subquery. Proof sketch: the definition of the resolver. -/
theorem resolveOperand_exists {index : Nat} {shape : SubqueryShape} (found : shapes.find index = some shape) :
    resolveOperand dqs scope shapes misuse (.exists index) = .ok (.exists index, none) := by
  simp [traced_arms, found]

/-- A scalar subquery resolves to its value, with the affinity of its result column, when the shapes know
the subquery as one with one result column. Proof sketch: the definition of the resolver, with
the shape of the subquery. -/
theorem resolveOperand_subquery {index : Nat} {shape : SubqueryShape} (found : shapes.column index = .ok shape) :
    resolveOperand dqs scope shapes misuse (.subquery index) = .ok (.subquery index, shape.affinity) := by
  simp [traced_arms, found, Except.map]

/-- {lit}`x [NOT] IN (q)` resolves the operand and reads the one result column of the subquery
({name}`SubqueryShapes.column`); it compares under the affinity of the two
({name}`comparisonAffinity`) and the collation {name}`inCollation`, and has no affinity. The law is
an equation of the resolver, so {lit}`simp` rewrites the operand in place. Proof sketch: the definition of
the resolver. -/
theorem resolveOperand_inQuery (operand : Syntax.Expr) (index : Nat) (negated : Bool) :
    resolveOperand dqs scope shapes misuse (.inQuery operand index negated) = (do
      let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
      let shape ← shapes.column index
      .ok (.inQuery a.1 index (comparisonAffinity a.2 shape.affinity) (inCollation scope operand shape) negated, none)) := by
  simp [traced_arms]

/-- For a statement with one subquery whose shape has no parent, the only subquery is known to the
statement's own query: its shapes find index 0. Proof sketch: the base of the shapes of the statement's
query is 0, and the one shape is at position 0. -/
theorem SubqueryShapes.find_only {shape : SubqueryShape} (parentless : shape.parent = none) :
    ({ later := [shape] } : SubqueryShapes).find 0 = some shape := by
  simp [SubqueryShapes.find, SubqueryShapes.base, parentless]

/-- For a statement with one subquery whose shape has no parent and one result column, the
shapes of the statement's query give that shape for result column 0. The shape can have a
derived column. Proof sketch: {name}`SubqueryShapes.find_only` and the test of the column count. -/
theorem SubqueryShapes.column_only {shape : SubqueryShape} (parentless : shape.parent = none)
    (one : shape.columns = 1) :
    ({ later := [shape] } : SubqueryShapes).column 0 = .ok shape := by
  simp [SubqueryShapes.column, SubqueryShapes.find_only parentless, one]

/-! The resolution of a {lit}`SELECT` without {lit}`FROM` and with one subquery (ADR 0017, S4):
the statement {lit}`SELECT e WHERE c(q)` where {lit}`c` names the subquery {lit}`q` once or more. The
subquery is resolved first, in the scope of its own sources, and the shapes of the result give the
resolution of the statement's own query. The lemma takes both resolutions as hypotheses, because
the catalog is free: a proof of a claim over every database gives them from the table that the
subquery names. -/

/-- For every {lit}`SELECT` statement of an ordinary query without parent or WITH declaration and a list of subqueries, whose resolution of
the query with the subqueries against the catalog of the state gives a resolved statement and
the same catalog, the resolution of the statement gives that statement and leaves the state as it is.
Proof sketch: the statement builds the query from its clauses, and the resolution of the
statement is that of the query. -/
theorem resolveStatement_select_of_resolveSelect (context : ResolveContext) (state : ResolveState)
    (query : Syntax.Subquery) (subqueries : List Syntax.Subquery) (parent : query.parent = none)
    (ordinary : query.commonTable = none) (statement : Resolved.Statement)
    (resolved : resolveSelect context state.catalog query subqueries = .ok (statement, state.catalog)) :
    resolveStatement context state (.select query.columns query.source query.joins query.filter query.groupBy
        query.orderBy query.limit query.offset subqueries query.having query.distinct query.compound) =
      .ok (statement, state) := by
  have rebuilt : ({ query with parent := none, commonTable := none } : Syntax.Subquery) = query := by
    cases query
    simp_all
  have unfolded : resolveStatement context state (.select query.columns query.source query.joins query.filter
      query.groupBy query.orderBy query.limit query.offset subqueries query.having query.distinct query.compound) =
      state.withCatalog (resolveSelect context state.catalog { query with parent := none, commonTable := none } subqueries) := rfl
  rw [unfolded, rebuilt, resolved]
  rfl

/-! The resolution of {lit}`SELECT 1 WHERE c(SELECT e FROM t WHERE p)` (ADR 0017, S4), the statement whose
condition names a subquery with one expression column, such as {lit}`x IN (SELECT id FROM t WHERE p)` or a scalar
subquery: for a table that the catalog has, the statement resolves to the simple query without source and with the
condition {lit}`c`, and the one subquery, the simple query of the first source of the table with the condition that
{lit}`p` resolves to and the one column that {lit}`e` resolves to in the scope of the table. -/

/-- For every statement {lit}`SELECT 1 WHERE c` with one subquery {lit}`SELECT e FROM t WHERE p` of a table that the catalog of the
state has at a position, without table-function arguments, where {lit}`e` is no function call, has no aggregate call and resolves in
the scope of the table to an expression without a fallible call, {lit}`p` resolves in the scope of the table, and {lit}`c`
resolves to a condition without a fallible call for every lowest position of a one-column subquery with the collations of
{lit}`e` and its declared-type origin ({name}`scalarShape`), resolution gives the simple query without source,
with that condition and the literal one,
and the simple query of the first source of the table with the condition of {lit}`p` and the column of {lit}`e` as its one subquery,
and leaves the state as it is. The source reference has no indexed query.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch: {name}`resolveStatement_select_of_resolveSelect` and
{name}`resolveSelect_noFrom_one_subquery`; the subquery resolves by {name}`resolveQueryBody_simple` in the scope of its table
with the column of {name}`resolveColumns_scalar`, its shape is a one-column shape ({name}`subqueryShape_scalar`), and the
statement's query resolves by {name}`resolveQueryBody_simple` in the empty scope with that shape. -/
theorem resolveStatement_selectOne_scalar (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (value : Syntax.Expr) (text : String) (subFilter : Option Syntax.Expr)
    (mainFilter : Syntax.Expr) (position : Nat) (table : CatalogTable) (subCondition : Option Resolved.Expr)
    (mainCondition : Resolved.Expr) (expression : Resolved.Expr) (affinity : Option Affinity)
    (notCall : value.isCall = false) (noAggregate : value.aggregateCalls.isEmpty = true)
    (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none) (found : state.catalog.findTable reference.table = some (position, table))
    (operand : resolveOperand context.profile.dqsDml (tableScope state.catalog reference position table)
      { current := some 0 } false value = .ok (expression, affinity))
    (valuePlain : expression.any Resolved.Expr.isFallibleCall = false)
    (subResolves : FilterResolves context.profile.dqsDml (tableScope state.catalog reference position table) []
      subFilter subCondition { current := some 0 })
    (mainResolves : ∀ lowest : Option Nat,
      FilterResolves context.profile.dqsDml [] [] (some mainFilter) (some mainCondition)
        { later := [scalarShape affinity value.explicitCollation (value.columnCollation
          (tableScope state.catalog reference position table)) lowest
          (value.originType (tableScope state.catalog reference position table) { current := some 0 })] })
    (plain : mainCondition.any Resolved.Expr.isFallibleCall = false) :
    resolveStatement context state (.select [.expression (.numeric "1") none "1"] none [] (some mainFilter) [] [] none none
        [Syntax.Subquery.mk [.expression value none text] (some reference) [] subFilter [] [] none none none none
          false none none] none false none) =
      .ok (.query (Resolved.Query.selectOneWhere mainCondition)
        [Resolved.Query.simple [Resolved.QuerySource.first position] subCondition [.scalar expression]
          [(definedName (tableScope state.catalog reference position table) value).getD text]], state) := by
  have simple : ∀ source filter, (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] source [] filter [] [] none none
      none none false none none).Simple := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have noFeed : (([[(Resolved.Output.scalar (.literal (.integer 1)), "1", (none : Option Affinity))]] :
      List (List (Resolved.Output × String × Option Affinity))).flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false := by
    simp [Resolved.Expr.any_step _ (.literal _), Resolved.Expr.isFallibleCall_step]
  have subSimple : (Syntax.Subquery.mk [.expression value none text] (some reference) [] subFilter [] [] none none none none
      false none none).Simple := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simpa using noAggregate⟩
  have subBody := resolveQueryBody_simple context.profile.dqsDml (tableScope state.catalog reference position table)
    (some 0) [] [] _ (Syntax.Subquery.mk [.expression value none text] (some reference) [] subFilter [] [] none none
      none none false none none) subSimple _ subCondition _
    (resolveColumns_scalar _ _ _ value text expression affinity notCall operand)
    (by simpa [resultAliases] using subResolves) (resolvePendingSources_table _ _ position)
    (by simp; exact Resolved.Expr.any_and_eq_false _ _ expression valuePlain)
  obtain ⟨lowest, shapeIs⟩ := subqueryShape_scalar (tableScope state.catalog reference position table)
    { current := some 0 } value none text (some reference) subFilter
    (Resolved.Query.simple [Resolved.QuerySource.first position] subCondition [.scalar expression]
      [(definedName (tableScope state.catalog reference position table) value).getD text]) affinity rfl
  have ordinary : value.flexibleNumeric (tableScope state.catalog reference position table)
      { current := some 0 } = false := by simp [tableScope, Syntax.Expr.flexibleNumeric_singleAt]
  rw [ordinary] at shapeIs
  have mainBody := resolveQueryBody_simple context.profile.dqsDml [] none
    [scalarShape affinity value.explicitCollation (value.columnCollation (tableScope state.catalog reference position table))
      lowest (value.originType (tableScope state.catalog reference position table) { current := some 0 })] [] []
    (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] none [] (some mainFilter) [] [] none none none none false none none)
    (simple _ _) _ (some mainCondition) _ (resolveColumns_one _ _ _)
    (by simpa [resultAliases] using mainResolves lowest) (resolvePendingSources_nil _ _) noFeed
  refine resolveStatement_select_of_resolveSelect context state
    (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] none [] (some mainFilter) [] [] none none none none false none none)
    _ rfl rfl _ ?_
  refine resolveSelect_noFrom_one_subquery context state.catalog _ _ rfl rfl rfl (by simp [starIssue]) rfl rfl rfl _ _
    (resolveSources_table state.catalog reference position table namedSource current arguments found) (by simp [starIssue]) _ _
    (by simpa [resultAliases] using subBody) _ shapeIs.symm _ _ (by simpa using mainBody) ?_
  simp [Resolved.Query.expressions, Resolved.Query.keptExpressions, Resolved.Query.simple, Resolved.Output.scalars,
    Resolved.Output.operands, plain, Resolved.Expr.any_step _ (.literal _), Resolved.Expr.isFallibleCall_step]

/-! The resolution of {lit}`SELECT 1 WHERE c(EXISTS (SELECT 1 FROM t WHERE p))` (ADR 0017, S4),
the query form of "some row satisfies {lit}`p`" as a subquery: for a table that the catalog has, the statement
resolves to the simple query without source and with the condition {lit}`c`, and the one subquery, the simple
query of the first source of the table with the condition that {lit}`p` resolves to in the scope of the table. -/

/-- For every statement {lit}`SELECT 1 WHERE c` with one subquery {lit}`SELECT 1 FROM t WHERE p` of a table that
the catalog of the state has at a position, without table-function arguments, where {lit}`p` resolves in the
scope of the table to a condition, {lit}`c` resolves to a condition that has no fallible call for every shape of
the subquery that has no parent, resolution gives the simple query without source and with that condition,
the literal one named {lit}`"1"`, and the simple query of the first source of the table with the condition of
{lit}`p` as its one subquery, and leaves the state as it is. The source reference has no indexed query.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch:
{name}`resolveStatement_select_of_resolveSelect` and {name}`resolveSelect_noFrom_one_subquery`; both
bodies resolve by {name}`resolveQueryBody_simple`, the subquery in the scope of its table
({name}`resolveSources_table`, {name}`resolvePendingSources_table`) and the statement's query in the empty
scope with the shape of the subquery. -/
theorem resolveStatement_selectOne_subquery (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (subFilter : Option Syntax.Expr) (mainFilter : Syntax.Expr)
    (position : Nat) (table : CatalogTable) (subCondition : Option Resolved.Expr) (mainCondition : Resolved.Expr)
    (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none) (found : state.catalog.findTable reference.table = some (position, table))
    (subResolves : FilterResolves context.profile.dqsDml (tableScope state.catalog reference position table) []
      subFilter subCondition { current := some 0 })
    (mainResolves : ∀ shape : SubqueryShape, shape.parent = none →
      FilterResolves context.profile.dqsDml [] [] (some mainFilter) (some mainCondition) { later := [shape] })
    (plain : mainCondition.any Resolved.Expr.isFallibleCall = false) :
    resolveStatement context state (.select [.expression (.numeric "1") none "1"] none [] (some mainFilter) [] [] none none
        [Syntax.Subquery.mk [.expression (.numeric "1") none "1"] (some reference) [] subFilter [] [] none none none none false none none]
        none false none) =
      .ok (.query (Resolved.Query.simple [] (some mainCondition) [.scalar (.literal (.integer 1))] ["1"])
        [Resolved.Query.simple [Resolved.QuerySource.first position] subCondition [.scalar (.literal (.integer 1))] ["1"]], state) := by
  have simple : ∀ source filter, (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] source [] filter [] [] none none
      none none false none none).Simple := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have noFeed : (([[(Resolved.Output.scalar (.literal (.integer 1)), "1", (none : Option Affinity))]] :
      List (List (Resolved.Output × String × Option Affinity))).flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false := by
    simp [Resolved.Expr.any_step _ (.literal _), Resolved.Expr.isFallibleCall_step]
  have subBody := resolveQueryBody_simple context.profile.dqsDml (tableScope state.catalog reference position table)
    (some 0) [] [] _ (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] (some reference) [] subFilter [] [] none none
      none none false none none) (simple _ _) _ subCondition _
    (resolveColumns_one _ _ _) (by simpa [resultAliases] using subResolves)
    (resolvePendingSources_table _ _ position) noFeed
  have mainBody := fun shape (parentless : shape.parent = none) =>
    resolveQueryBody_simple context.profile.dqsDml [] none [shape] [] [] (Syntax.Subquery.mk [.expression (.numeric "1") none "1"]
      none [] (some mainFilter) [] [] none none none none false none none) (simple _ _) _ (some mainCondition) _
    (resolveColumns_one _ _ _) (by simpa [resultAliases] using mainResolves shape parentless) (resolvePendingSources_nil _ _) noFeed
  refine resolveStatement_select_of_resolveSelect context state
    (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] none [] (some mainFilter) [] [] none none none none false none none)
    _ rfl rfl _ ?_
  refine resolveSelect_noFrom_one_subquery context state.catalog _ _ rfl rfl rfl (by simp [starIssue]) rfl rfl rfl _ _
    (resolveSources_table state.catalog reference position table namedSource current arguments found) (by simp [starIssue]) _ _
    (by simpa [resultAliases] using subBody) _ rfl _ _ (by simpa using mainBody _ rfl) ?_
  simp [Resolved.Query.expressions, Resolved.Query.keptExpressions, Resolved.Query.simple, Resolved.Output.scalars,
    Resolved.Output.operands, plain, Resolved.Expr.any_step _ (.literal _), Resolved.Expr.isFallibleCall_step]

/-- For every statement {lit}`SELECT 1 WHERE EXISTS (SELECT 1 FROM t WHERE p)` of a table that the catalog of the
state has at a position, without table-function arguments, where {lit}`p` resolves in the scope of the table to a
condition, resolution gives the simple query without source and with the condition {lit}`EXISTS` of subquery 0, and the
simple query of the first source of the table with the condition of {lit}`p` as its one subquery, and leaves the
state as it is. The source reference has no indexed query.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch: {name}`resolveStatement_selectOne_subquery`; {lit}`EXISTS` resolves for the shape of the only
subquery ({name}`resolveOperand_exists`, {name}`SubqueryShapes.find_only`). -/
theorem resolveStatement_selectOne_exists (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (subFilter : Option Syntax.Expr) (position : Nat) (table : CatalogTable)
    (subCondition : Option Resolved.Expr) (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none)
    (found : state.catalog.findTable reference.table = some (position, table))
    (subResolves : FilterResolves context.profile.dqsDml (tableScope state.catalog reference position table) []
      subFilter subCondition { current := some 0 }) :
    resolveStatement context state (.select [.expression (.numeric "1") none "1"] none [] (some (.exists 0)) [] [] none none
        [Syntax.Subquery.mk [.expression (.numeric "1") none "1"] (some reference) [] subFilter [] [] none none none none false none none]
        none false none) =
      .ok (.query (Resolved.Query.selectOneWhere (.exists 0))
        [Resolved.Query.simple [Resolved.QuerySource.first position] subCondition [.scalar (.literal (.integer 1))] ["1"]], state) :=
  resolveStatement_selectOne_subquery context state reference subFilter (.exists 0) position table subCondition (.exists 0)
    namedSource current arguments found subResolves (fun _ parentless => FilterResolves.of_term (by simp [namesAlias])
      (resolveOperand_exists (SubqueryShapes.find_only parentless)) ) (by simp [Resolved.Expr.any_step _ (.exists _), Resolved.Expr.isFallibleCall_step])

/-- For every statement {lit}`SELECT 1 WHERE NOT EXISTS (SELECT 1 FROM t WHERE p)` as in
{name}`resolveStatement_selectOne_exists`, resolution gives the simple query without source and with the condition
{lit}`NOT EXISTS` of subquery 0, and the same subquery. The source reference has no indexed query.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch: {name}`resolveStatement_selectOne_subquery`;
{lit}`NOT` resolves its operand as a condition ({name}`resolveOperand_not`). -/
theorem resolveStatement_selectOne_notExists (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (subFilter : Option Syntax.Expr) (position : Nat) (table : CatalogTable)
    (subCondition : Option Resolved.Expr) (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none)
    (found : state.catalog.findTable reference.table = some (position, table))
    (subResolves : FilterResolves context.profile.dqsDml (tableScope state.catalog reference position table) []
      subFilter subCondition { current := some 0 }) :
    resolveStatement context state (.select [.expression (.numeric "1") none "1"] none [] (some (.not (.exists 0))) [] [] none none
        [Syntax.Subquery.mk [.expression (.numeric "1") none "1"] (some reference) [] subFilter [] [] none none none none false none none]
        none false none) =
      .ok (.query (Resolved.Query.selectOneWhere (.not (.exists 0)))
        [Resolved.Query.simple [Resolved.QuerySource.first position] subCondition [.scalar (.literal (.integer 1))] ["1"]], state) :=
  resolveStatement_selectOne_subquery context state reference subFilter (.not (.exists 0)) position table subCondition
    (.not (.exists 0)) namedSource current arguments found subResolves (fun _ parentless => FilterResolves.of_term (term := .not (.exists 0))
      (result := (.not (.exists 0), none)) (by simp [namesAlias])
      (by simp [resolveOperand_not, condition, resolveOperand_exists (SubqueryShapes.find_only parentless), Bind.bind,
        Except.bind])) (by simp [Resolved.Expr.any_step _ (.not _), Resolved.Expr.any_step _ (.exists _), Resolved.Expr.isFallibleCall_step])

end Belay.Sqlite.Model
