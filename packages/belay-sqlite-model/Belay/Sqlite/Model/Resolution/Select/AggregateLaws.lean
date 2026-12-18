module

public import Belay.Sqlite.Model.Resolution.Ddl.StatementResolve
public import Belay.Sqlite.Model.Resolution.Select.Aggregates
public import Belay.Sqlite.Model.Resolution.Select.FunctionCalls
public import Belay.Sqlite.Model.Resolution.Select.Operands
public import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
public import Belay.Sqlite.Model.Resolution.Select.QueryBody
public import Belay.Sqlite.Model.Resolution.Select.ResultColumns
public import Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
public import Belay.Sqlite.Model.Resolution.Select.Subqueries
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Resolution.Scope.ScopeLaws
import Belay.Sqlite.Model.Resolution.Select.ColumnResolutionLaws
import Belay.Sqlite.Model.Resolution.Select.OperandLaws
import Lean.Meta.Tactic.Simp.RegisterCommand -- shake: keep (compile-time simp dependencies)
import all Belay.Sqlite.Model.Resolution.Scope.Bindings
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Select.Aggregates
import all Belay.Sqlite.Model.Resolution.Select.ColumnResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.CorrelatedQueryLaws
import all Belay.Sqlite.Model.Resolution.Select.DerivedColumns
import all Belay.Sqlite.Model.Resolution.Select.FunctionCalls
import all Belay.Sqlite.Model.Resolution.Select.Functions
import all Belay.Sqlite.Model.Resolution.Select.JoinUsing
import all Belay.Sqlite.Model.Resolution.Select.QueryAffinity
import all Belay.Sqlite.Model.Resolution.Select.QueryBody
import all Belay.Sqlite.Model.Resolution.Select.ResultColumns
import all Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
import all Belay.Sqlite.Model.Resolution.Select.Subqueries
import all Belay.Sqlite.Model.Resolution.Select.SubquerySelectionLaws
import all Belay.Sqlite.Model.Resolution.Select.SyntaxExpressions

public section

set_option doc.verso true

/-! Resolve the result column and body of a single-aggregate SELECT. -/

namespace Belay.Sqlite.Model

/-- For every subquery shapes that have zero outer cells ({lit}`shapes.outer = 0`): the result column {lit}`agg(x)`,
where the name {lit}`agg` names an aggregate of one operand ({name}`aggregateNamed`) that does not write JSON and the
operand {lit}`x` resolves ({name}`resolveOperand`) to an expression, resolves to that aggregate of the resolved operand,
with the collation of the operand (only {lit}`min` and {lit}`max` use it), named by its alias or else its text, with no
affinity. Proof sketch: unfold the resolver; the name gives the aggregate, and the operand resolves by the hypothesis. -/
theorem resolveColumns_aggregate (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (name : String)
    (operand : Syntax.Expr) (alias : Option Identifier) (text : String)
    (build : Resolved.Expr → Resolved.Aggregate) (named : aggregateNamed name = some build) (resolved : Resolved.Expr)
    (affinity : Option Affinity) (operandOk : resolveOperand dqs scope shapes true operand = .ok (resolved, affinity))
    (outerZero : shapes.outer = 0) (noJson : (build resolved).writesJson = false) :
    resolveAll (resolveResultColumn dqs scope shapes) [.expression (.call name [operand]) alias text] =
      .ok [[(.aggregate ((build resolved).withCollation (operand.collationIn scope)), (alias.map (·.text)).getD text,
        none)]] := by
  have notJson : ¬ (build resolved).writesJson = true := by simp [noJson]
  simp [resolveAll, resolveAllFrom, resolveResultColumn_expression, named, operandOk, outerZero, notJson, Resolved.Expr.readsUnder,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- For every query whose one result column is an aggregate call, without grouping, ordering and {lit}`HAVING`, and
whose call resolves to the aggregate {lit}`a`, the deciding call is {lit}`a` when it is {lit}`min` or {lit}`max`
({name}`Resolved.Aggregate.minOrMax`), and none otherwise. Proof sketch: the query's one call is the
result column itself, so it is listed once and resolves to the output {lit}`a`; then split on whether
{lit}`a` is {lit}`min` or {lit}`max`. -/
theorem decidingCall_aggregateColumn (scope : Scope) (source : Option Syntax.TableReference)
    (filter : Option Syntax.Expr) (name : String) (operand : Syntax.Expr) (alias : Option Identifier) (text : String)
    (called : aggregateCall (.call name [operand]) = true) (a : Resolved.Aggregate) :
    decidingCall scope (Syntax.Subquery.mk [.expression (.call name [operand]) alias text] source [] filter [] [] none none none
        none false none none) [] [] (writtenResults scope [.expression (.call name [operand]) alias text]) [.aggregate a] =
      a.minOrMax := by
  cases minMax : a.minOrMax <;>
    simp [decidingCall, writtenResults, Syntax.Expr.indexIn, Syntax.Expr.aggregateCalls, called, Syntax.Expr.same_self,
      minMax]

/-- For every query {lit}`SELECT agg(x) FROM … WHERE p` without join, grouping, ordering, window, {lit}`HAVING`,
{lit}`DISTINCT` and compound, whose aggregate {lit}`agg` is one of one operand that does not write JSON
({name}`aggregateNamed`), whose operand, pending sources and {lit}`WHERE` condition resolve, the body resolves to the
whole-table aggregate query of its sources and condition ({name}`Resolved.Query.aggregateOf`), named by the alias of
its result column or else its text, with no affinity. Proof sketch: unfold the resolver; the query is an aggregate
query, the call is the result column itself, so it lists no aggregate, and every clause that the query lacks
resolves to its empty form; then follow the steps with the hypotheses. -/
theorem resolveQueryBody_aggregate (dqs : Bool) (scope : Scope) (current : Option Nat) (later : List SubqueryShape)
    (outerAliases : List Identifier) (pending : List PendingSource) (source : Option Syntax.TableReference)
    (filter : Option Syntax.Expr) (name : String) (operand : Syntax.Expr) (alias : Option Identifier) (text : String)
    (build : Resolved.Expr → Resolved.Aggregate) (named : aggregateNamed name = some build) (resolved : Resolved.Expr)
    (affinity : Option Affinity)
    (operandOk : resolveOperand dqs scope { current, later } true operand = .ok (resolved, affinity))
    (noJson : (build resolved).writesJson = false) (condition : Option Resolved.Expr)
    (sources : List Resolved.QuerySource)
    (resolves : FilterResolves dqs scope
      ((resultAliases scope [.expression (.call name [operand]) alias text]).filterMap id ++ outerAliases)
      filter condition { current, later })
    (pendingOk : resolvePendingSources dqs scope pending = .ok sources) :
    resolveQueryBody dqs scope { current, later } outerAliases pending
        (Syntax.Subquery.mk [.expression (.call name [operand]) alias text] source [] filter [] [] none none none none
          false none none) =
      .ok (Resolved.Query.aggregateOf sources condition
        ((build resolved).withCollation (operand.collationIn scope)) ((alias.map (·.text)).getD text), none) := by
  have called : aggregateCall (.call name [operand]) = true := by simp [aggregateCall, named]
  have columns := resolveColumns_aggregate dqs scope { current, later } name operand alias text build named resolved
    affinity operandOk rfl noJson
  have aggregates : (Syntax.Expr.call name [operand]).aggregateCalls = [.call name [operand]] := by
    simp [Syntax.Expr.aggregateCalls, called]
  rw [resolveQueryBody_arm]
  dsimp only
  have nothing : ∀ {α β : Type} (f : Nat → α → Except ValueIssue β), resolveAll f [] = .ok [] := fun f => by
    simp [resolveAll, resolveAllFrom]
  simp only [List.any_cons, List.any_nil, Bool.or_false, aggregates, List.isEmpty_cons, Bool.not_false, Bool.not_true, called,
    List.isEmpty_nil, Bool.or_true, ite_true, Bool.true_and, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Option.toList_none, Syntax.Expr.distinctList, List.foldl_nil, Bool.not_eq_true',
    columns, nothing, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rcases resolves with ⟨found, rfl⟩ | ⟨term, expression, affinity, found, rfl, names, ok⟩
  · simp [aliasJoinItem?, found, pendingOk, windowValue, windowSkipsFailure, groupedOutput, Resolved.Query.aggregateOf,
      Resolved.Output.canFail_aggregate, firstRowResults, decidingCall_aggregateColumn scope source _ name operand alias text called]
  · simp [aliasJoinItem?, found, pendingOk, names, ok, windowValue, windowSkipsFailure, groupedOutput, Resolved.Query.aggregateOf,
      Model.condition, Resolved.Output.canFail_aggregate, firstRowResults,
      decidingCall_aggregateColumn scope source _ name operand alias text called]

/-! The resolution of the whole-table aggregate query {lit}`SELECT agg(x) FROM t WHERE p` (ADR 0017, S4), such as
{lit}`SELECT sum(c) FROM t`: the body of the query, with its one result column an aggregate of one operand and its
{lit}`WHERE` condition, resolves to the whole-table aggregate query
({lit}`Resolved.Query.aggregateOf`, defined below) of its resolved sources, condition and aggregate. The lemmas
take the resolved sources, operand and condition as hypotheses, because the catalog is free. -/

/-- For every statement {lit}`SELECT agg(x) FROM t WHERE p` (or without {lit}`WHERE`) of a table that the catalog of the
state has at a position, without table-function arguments, whose aggregate {lit}`agg` is one of one operand that does not write
JSON ({name}`aggregateNamed`), whose operand resolves in the scope of the table and whose condition resolves
({name}`FilterResolves`), resolution gives the whole-table aggregate query of the first source of the table
({name}`Resolved.Query.aggregateOf`), with no subquery, and leaves the state as it is. The source reference has no indexed query.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch:
{name}`resolveStatement_select_of_resolveSelect` and {name}`resolveSelect_no_subqueries`; the body resolves by
{name}`resolveQueryBody_aggregate` in the scope of the table ({name}`resolveSources_table`,
{name}`resolvePendingSources_table`). -/
theorem resolveStatement_select_aggregate (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (filter : Option Syntax.Expr) (name : String) (operand : Syntax.Expr)
    (alias : Option Identifier) (text : String) (build : Resolved.Expr → Resolved.Aggregate)
    (named : aggregateNamed name = some build) (position : Nat) (table : CatalogTable) (resolved : Resolved.Expr)
    (affinity : Option Affinity) (condition : Option Resolved.Expr) (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none)
    (found : state.catalog.findTable reference.table = some (position, table))
    (operandOk : resolveOperand context.profile.dqsDml (tableScope state.catalog reference position table)
      { current := none, later := [] } true operand = .ok (resolved, affinity))
    (noJson : (build resolved).writesJson = false)
    (resolves : FilterResolves context.profile.dqsDml (tableScope state.catalog reference position table)
      ((resultAliases (tableScope state.catalog reference position table)
        [.expression (.call name [operand]) alias text]).filterMap id) filter condition { current := none, later := [] }) :
    resolveStatement context state (.select [.expression (.call name [operand]) alias text] (some reference) [] filter [] []
        none none [] none false none) =
      .ok (.query (Resolved.Query.aggregateOf [Resolved.QuerySource.first position] condition
        ((build resolved).withCollation (operand.collationIn (tableScope state.catalog reference position table)))
        ((alias.map (·.text)).getD text)) [], state) := by
  refine resolveStatement_select_of_resolveSelect context state
    (Syntax.Subquery.mk [.expression (.call name [operand]) alias text] (some reference) [] filter [] [] none none none
      none false none none) [] rfl rfl _ ?_
  refine resolveSelect_no_subqueries context state.catalog _ _ none _ _ rfl rfl
    (resolveSources_table state.catalog reference position table namedSource current arguments found) (by simp [starIssue]) ?_
  have body := resolveQueryBody_aggregate context.profile.dqsDml (tableScope state.catalog reference position table)
    none [] [] _ (some reference) filter name operand alias text build named resolved affinity operandOk noJson condition
    _ (by simpa using resolves) (resolvePendingSources_table _ _ position)
  exact body

/-! The resolution of the count query {lit}`SELECT count(*) FROM t WHERE p` (ADR 0017, S4): the body of the
query, with its one result column {lit}`count(*)` and its {lit}`WHERE` condition, resolves to the count query
({name}`Belay.Sqlite.Model.Resolved.Query.countOf`) of its resolved sources and condition. The lemma
takes the resolved sources and condition as hypotheses, because the catalog is free. -/

/-- The result column {lit}`count(*)` resolves, in any scope and with any shapes of subqueries, to the aggregate
that counts rows, named by its alias or else by its text, with no affinity. Proof sketch: unfold the resolver; the
name of the call is {lit}`count`. -/
theorem resolveColumns_countStar (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (name : String)
    (alias : Option Identifier) (text : String) (count : normalizeIdentifier name = "count") :
    resolveAll (resolveResultColumn dqs scope shapes) [.expression (.callStar name) alias text] =
      .ok [[(.aggregate .countRows, (alias.map (·.text)).getD text, none)]] := by
  simp [resolveAll, resolveAllFrom, resolveResultColumn_expression, count, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- For every query {lit}`SELECT count(*) FROM … WHERE p` without join, grouping, ordering, window,
{lit}`HAVING`, {lit}`DISTINCT` and compound, whose pending sources and {lit}`WHERE` condition resolve, the body resolves to the
count query of its sources and condition ({name}`Resolved.Query.countOf`), named by the alias of its result column or else its
text, with no affinity. Proof sketch: unfold the resolver; the query is an aggregate query, the call is the
result column itself, so it lists no aggregate, and every clause that the query lacks resolves to its empty form; then
follow the steps with the hypotheses. -/
theorem resolveQueryBody_count (dqs : Bool) (scope : Scope) (current : Option Nat) (later : List SubqueryShape)
    (outerAliases : List Identifier) (pending : List PendingSource) (source : Option Syntax.TableReference)
    (filter : Option Syntax.Expr) (name : String) (alias : Option Identifier) (text : String)
    (count : normalizeIdentifier name = "count") (condition : Option Resolved.Expr) (sources : List Resolved.QuerySource)
    (resolves : FilterResolves dqs scope ((resultAliases scope [.expression (.callStar name) alias text]).filterMap id ++ outerAliases)
      filter condition { current, later })
    (pendingOk : resolvePendingSources dqs scope pending = .ok sources) :
    resolveQueryBody dqs scope { current, later } outerAliases pending
        (Syntax.Subquery.mk [.expression (.callStar name) alias text] source [] filter [] [] none none none none false none none) =
      .ok (Resolved.Query.countOf sources condition ((alias.map (·.text)).getD text), none) := by
  have called : aggregateCall (.callStar name) = true := by simp [aggregateCall, count]
  have columns := resolveColumns_countStar dqs scope { current, later } name alias text count
  have aggregates : (Syntax.Expr.callStar name).aggregateCalls = [.callStar name] := by
    simp [Syntax.Expr.aggregateCalls, called]
  rw [resolveQueryBody_arm]
  dsimp only
  have nothing : ∀ {α β : Type} (f : Nat → α → Except ValueIssue β), resolveAll f [] = .ok [] := fun f => by
    simp [resolveAll, resolveAllFrom]
  simp only [List.any_cons, List.any_nil, Bool.or_false, aggregates, List.isEmpty_cons, Bool.not_false, Bool.not_true, called,
    List.isEmpty_nil, Bool.or_true, ite_true, Bool.true_and, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Option.toList_none, Syntax.Expr.distinctList, List.foldl_nil, Bool.not_eq_true',
    columns, nothing, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rcases resolves with ⟨found, rfl⟩ | ⟨term, expression, affinity, found, rfl, names, ok⟩
  · simp [aliasJoinItem?, found, pendingOk, windowValue, windowSkipsFailure, groupedOutput, Resolved.Query.countOf, Resolved.Output.canFail_aggregate,
      decidingCall, writtenResults, Syntax.Expr.indexIn, aggregates, Syntax.Expr.same_self, Resolved.Aggregate.minOrMax_countRows]
  · simp [aliasJoinItem?, found, pendingOk, names, ok, windowValue, windowSkipsFailure, groupedOutput, Resolved.Query.countOf,
      Model.condition, Resolved.Output.canFail_aggregate, decidingCall, writtenResults,
      Syntax.Expr.indexIn, aggregates, Syntax.Expr.same_self, Resolved.Aggregate.minOrMax_countRows]

/-! The shape of a count subquery has one result column. -/

/-- The shape of a scalar subquery {lit}`(SELECT count(*) …)` that no query surrounds: one result column, with
no affinity and no collation, that is no derived table, and that reads the lowest cell position
{lit}`lowest`. -/
def countShape (lowest : Option Nat) : SubqueryShape :=
  { parent := none, columns := 1, affinity := none, explicitCollation := none, columnCollation := none, lowest,
    derived := false }

/-- For every scope, shapes, subquery syntax of the form {lit}`SELECT count(*) …` and resolved count query, the shape
that resolution records for the subquery is the shape of a count query ({name}`countShape`) for some lowest
position. Proof sketch: the subquery has no parent, its resolved query has one column, its result column
{lit}`count(*)` has no affinity and no collation, and the lowest position is a fold that the lemma leaves
open. -/
theorem subqueryShape_count (scope : Scope) (shapes : SubqueryShapes) (source : Option Syntax.TableReference)
    (filter : Option Syntax.Expr) (name : String) (alias : Option Identifier) (text : String) (query : Resolved.Query)
    (columns : query.columns = [.aggregate .countRows]) :
    ∃ lowest, subqueryShape scope shapes (Syntax.Subquery.mk [.expression (.callStar name) alias text] source []
      filter [] [] none none none none false none none) query none = countShape lowest := by
  simp [subqueryShape, firstCollations, Syntax.Expr.explicitCollation, Syntax.Expr.columnCollation, columns, countShape,
    resultOriginTypes, Syntax.Expr.originType, resultFlexibleNumerics, Syntax.Expr.flexibleNumeric]

/-! The resolution of {lit}`SELECT 1 WHERE c(SELECT count(*) FROM t WHERE p)` (ADR 0017, S4), the query form
of a bound on the number of rows: for a table that the catalog has, the statement resolves to the simple
query without source and with the condition {lit}`c`, and the one subquery, the count query of the first
source of the table with the condition that {lit}`p` resolves to in the scope of the table. -/

/-- For every statement {lit}`SELECT 1 WHERE c` with one subquery {lit}`SELECT count(*) FROM t WHERE p` of a table that
the catalog of the state has at a position, without table-function arguments, where {lit}`p` resolves in the
scope of the table to a condition, {lit}`c` resolves to a condition that has no fallible call for every shape of a
count query ({name}`countShape`), resolution gives the simple query without source and with that condition, the
literal one named {lit}`"1"`, and the count query of the first source of the table with the condition of {lit}`p` as its
one subquery, and leaves the state as it is. The source reference has no indexed query.
The table reference names no schema: it is not a {lit}`before.t` source. Proof sketch: {name}`resolveStatement_select_of_resolveSelect` and
{name}`resolveSelect_noFrom_one_subquery`; the subquery resolves by {name}`resolveQueryBody_count` in the scope of its table
({name}`resolveSources_table`, {name}`resolvePendingSources_table`), its shape is that of a count query
({name}`subqueryShape_count`), and the statement's query resolves by {name}`resolveQueryBody_simple` in the empty scope
with that shape. -/
theorem resolveStatement_selectOne_count (context : ResolveContext) (state : ResolveState)
    (reference : Syntax.TableReference) (subFilter : Option Syntax.Expr) (mainFilter : Syntax.Expr)
    (position : Nat) (table : CatalogTable) (subCondition : Option Resolved.Expr) (mainCondition : Resolved.Expr)
    (name : String) (text : String) (count : normalizeIdentifier name = "count")
    (namedSource : reference.query = none) (current : reference.schema = none) (arguments : reference.arguments = none) (found : state.catalog.findTable reference.table = some (position, table))
    (subResolves : FilterResolves context.profile.dqsDml (tableScope state.catalog reference position table) []
      subFilter subCondition { current := some 0 })
    (mainResolves : ∀ lowest : Option Nat,
      FilterResolves context.profile.dqsDml [] [] (some mainFilter) (some mainCondition) { later := [countShape lowest] })
    (plain : mainCondition.any Resolved.Expr.isFallibleCall = false) :
    resolveStatement context state (.select [.expression (.numeric "1") none "1"] none [] (some mainFilter) [] [] none none
        [Syntax.Subquery.mk [.expression (.callStar name) none text] (some reference) [] subFilter [] [] none none none none
          false none none] none false none) =
      .ok (.query (Resolved.Query.selectOneWhere mainCondition)
        [Resolved.Query.countOf [Resolved.QuerySource.first position] subCondition text], state) := by
  have simple : ∀ source filter, (Syntax.Subquery.mk [.expression (.numeric "1") none "1"] source [] filter [] [] none none
      none none false none none).Simple := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have noFeed : (([[(Resolved.Output.scalar (.literal (.integer 1)), "1", (none : Option Affinity))]] :
      List (List (Resolved.Output × String × Option Affinity))).flatten.filterMap fun (output, _) => match output with
      | .scalar expression => some expression
      | .aggregate _ => none).any (fun expression =>
        expression.any fun node => node.isFallibleCall && node.any (· matches .aggregateValue _)) = false := by
    simp [Resolved.Expr.any_step _ (.literal _), Resolved.Expr.isFallibleCall_step]
  have subBody := resolveQueryBody_count context.profile.dqsDml (tableScope state.catalog reference position table) (some 0)
    [] [] _ (some reference) subFilter name none text count subCondition _ (by simpa [resultAliases] using subResolves)
    (resolvePendingSources_table _ _ position)
  obtain ⟨lowest, shapeIs⟩ := subqueryShape_count (tableScope state.catalog reference position table) { current := some 0 }
    (some reference) subFilter name none text
    (Resolved.Query.countOf [Resolved.QuerySource.first position] subCondition text) rfl
  have mainBody := resolveQueryBody_simple context.profile.dqsDml [] none [countShape lowest] [] []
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

/-! The resolution of the grouping term of the duplicate-key query (ADR 0017, S4 and S6), and of its condition
{lit}`HAVING count(*) > 1`: the lemmas take the resolved scope as a hypothesis, because the catalog is free. -/

/-- The grouping term {lit}`k` resolves ({name}`resolveGroupTerm`), for a query whose one result column has no alias and
resolves to the given output (a scalar expression, a name and an affinity) under the given collation, in a scope and
with shapes of subqueries, to the key {lit}`key` under the collation {lit}`collation`. The formula is exactly that
equation of the resolver: resolution succeeds, and its result is that key and that collation. It restricts the term
only as the resolver does, so the cases are those of the resolver: a name of a column of the scope (also under one
{lit}`COLLATE`) or a qualified name resolves to the column, and a name that is no column can resolve in the other ways
that {name}`resolveOperand` allows, such as a quoted text when the profile allows it ({lit}`dqs`) or the constants
{lit}`TRUE` and {lit}`FALSE`. The collation is the explicit one if there is one, else the collation of the column,
else {lit}`BINARY`. The result-column number {lit}`1` resolves to the result column with the given output collation, and
any other expression resolves as a {lit}`WHERE` operand with its collation ({lit}`GroupTermResolvesIn.expression`), for
example a parameter to a constant value with {lit}`BINARY`. A term that the resolver rejects, such as an aggregate call, a
subquery or a number other than {lit}`1`, makes the equation false. -/
def GroupTermResolvesIn (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (output : Resolved.Output × String × Option Affinity) (outputCollation : Collation) (term : Syntax.Expr)
    (key : Resolved.Expr) (collation : Collation) : Prop :=
  resolveGroupTerm dqs scope shapes [none] [output] [outputCollation] 0 term = .ok (key, collation)

/-- The grouping term {lit}`k` resolves ({name}`GroupTermResolvesIn`), for a query whose one result column is the literal
one named {lit}`"1"`, without alias and under {lit}`BINARY`, to the key {lit}`key` under the collation
{lit}`collation`. -/
def GroupTermResolves (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (term : Syntax.Expr) (key : Resolved.Expr)
    (collation : Collation) : Prop :=
  GroupTermResolvesIn dqs scope shapes (.scalar (.literal (.integer 1)), "1", none) .binary term key collation

/-- The grouping term resolves for the query whose result column is the literal one ({name}`GroupTermResolves`) exactly
when it resolves for the generic result column with the collation of the literal. Proof sketch: the collation of a
numeric literal is {lit}`BINARY`. -/
theorem GroupTermResolves.toIn {dqs : Bool} {scope : Scope} {shapes : SubqueryShapes} {term : Syntax.Expr}
    {key : Resolved.Expr} {collation : Collation} (resolves : GroupTermResolves dqs scope shapes term key collation) :
    GroupTermResolvesIn dqs scope shapes (.scalar (.literal (.integer 1)), "1", none)
      ((Syntax.Expr.numeric "1").collationIn scope) term key collation := by
  have binary : (Syntax.Expr.numeric "1").collationIn scope = .binary := by
    simp [Syntax.Expr.collationIn, Syntax.Expr.explicitCollation, Syntax.Expr.columnCollation]
  rw [binary]
  exact resolves

/-- For every catalog, table reference, position, table, shapes, result column, name and quote kind, if the table has a
column of that name at a position, the grouping term of that name resolves, in the scope of the table, to the cell of
that column under the collation of the column ({lit}`BINARY` when the column has none). The formula requires nothing of
a name that the table does not have. Proof sketch: the name resolves to the column alone
({name}`resolveName_one_source`) and the collation is the column collation of
{name}`Syntax.Expr.columnCollation_identifier_table`. -/
theorem GroupTermResolvesIn.identifier_table {dqs : Bool} {catalog : Catalog} {reference : Syntax.TableReference}
    {position : Nat} {table : CatalogTable} {shapes : SubqueryShapes} {output : Resolved.Output × String × Option Affinity}
    {outputCollation : Collation} {name : Identifier} {quote : Syntax.QuoteKind}
    {index : Nat} (found : columnPosition table.columns name = some index) :
    GroupTermResolvesIn dqs (tableScope catalog reference position table) shapes output outputCollation
      (.identifier name quote) (.column index) ((table.columns[index]?.map (·.collation)).getD .binary) := by
  have resolved : (tableScope catalog reference position table).resolveName name = .found index [index] :=
    resolveName_one_source_at found
  have collation := Syntax.Expr.columnCollation_identifier_table (catalog := catalog) (reference := reference)
    (position := position) (quote := quote) found
  unfold GroupTermResolvesIn
  rw [resolveGroupTerm_identifier_found (found := resolved) ..]
  simp only [tableScope, Scope.singleAt] at collation
  simp [tableScope, Scope.nameRead, Scope.nameOperand, Scope.singleAt, Scope.argumentCell, Scope.triggerCell,
    Syntax.Expr.collationIn, Syntax.Expr.explicitCollation, collation]
  rfl

/-- For every catalog, table reference, position, table, shapes, name and quote kind, if the table has a column of that
name at a position, the grouping term of that name resolves, for the query whose result column is the literal one, in
the scope of the table, to the cell of that column under the collation of the column. Proof sketch:
{name}`GroupTermResolvesIn.identifier_table`. -/
theorem GroupTermResolves.identifier_table {dqs : Bool} {catalog : Catalog} {reference : Syntax.TableReference}
    {position : Nat} {table : CatalogTable} {shapes : SubqueryShapes} {name : Identifier} {quote : Syntax.QuoteKind}
    {index : Nat} (found : columnPosition table.columns name = some index) :
    GroupTermResolves dqs (tableScope catalog reference position table) shapes (.identifier name quote) (.column index)
      ((table.columns[index]?.map (·.collation)).getD .binary) :=
  GroupTermResolvesIn.identifier_table found

/-- For every scope, shapes and name of a call, the condition {lit}`count(*) > 1` resolves, when the
aggregate calls of the query are the one call {lit}`count(*)`, to the comparison of the value of aggregate 0 with
the literal one, under {lit}`BINARY`, with no affinity. Proof sketch: unfold the resolver; the call is the aggregate
with index 0, and neither operand names a column. -/
theorem resolveOperand_moreThanOne (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (name : String)
    (aggregates : shapes.aggregates = [.callStar name]) :
    resolveOperand dqs scope shapes false (.compare .gt (.callStar name) (.numeric "1")) =
      .ok (.compare .gt none (.aggregateValue 0) (.literal (.integer 1)) .binary, none) := by
  have literal : queryNumeric "1" false = .ok (.integer 1) := by simp [queryNumeric, numericValue_one]
  simp [traced_arms, aggregates, Syntax.Expr.indexIn, Syntax.Expr.same_self, literal, truthTest, comparisonAffinity,
    comparisonCollation, Syntax.Expr.explicitCollation, Syntax.Expr.columnCollation, Bind.bind, Except.bind]
  rfl

/-- For every scope, shapes, result column and its collation, and every grouping term that is not a name, not under
{lit}`COLLATE`, not an integer ({name}`columnNumber`), with no aggregate call, no subquery and no result alias: if the term
resolves as a {lit}`WHERE` operand ({name}`resolveOperand`) to the key {lit}`key` with some affinity, the grouping term
resolves to that key under the collation of the term ({lit}`Syntax.Expr.collationIn`). The formula requires nothing of a
term whose operand does not resolve. Proof sketch: {name}`resolveGroupTerm_expression`, then
{name}`resolveGroupExpression_operand`; the only alias of the query is none. -/
theorem GroupTermResolvesIn.expression {dqs : Bool} {scope : Scope} {shapes : SubqueryShapes}
    {output : Resolved.Output × String × Option Affinity} {outputCollation : Collation} {term : Syntax.Expr}
    {key : Resolved.Expr} {affinity : Option Affinity}
    (notName : ∀ name quote, term ≠ .identifier name quote) (notCollate : ∀ operand name, term ≠ .collate operand name)
    (number : columnNumber term = none) (noAggregates : term.aggregateCalls = []) (noSubquery : term.hasSubquery = false)
    (resolves : resolveOperand dqs scope shapes true term = .ok (key, affinity)) :
    GroupTermResolvesIn dqs scope shapes output outputCollation term key (term.collationIn scope) := by
  unfold GroupTermResolvesIn
  rw [resolveGroupTerm_expression dqs scope shapes _ _ _ 0 term notName notCollate number,
    resolveGroupExpression_operand dqs scope shapes _ 0 term noAggregates noSubquery (by simp [namesAlias_nil]), resolves]
  rfl

end Belay.Sqlite.Model
