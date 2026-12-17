module

import Belay.Sqlite.Model.Forms.AggregateOutputLaws
import Belay.Sqlite.Model.Forms.SyntaxEqualityLaws
import Belay.Sqlite.Model.Resolution.Select.ResultColumnArmsLaws
import all Belay.Sqlite.Model.Resolution.Scope.ResolveAll
import all Belay.Sqlite.Model.Resolution.Select.AggregateQueries
import all Belay.Sqlite.Model.Resolution.Select.ExprForms
import all Belay.Sqlite.Model.Resolution.Select.GroupAssociation
import all Belay.Sqlite.Model.Resolution.Select.QueryAggregates
import all Belay.Sqlite.Model.Resolution.Select.QueryBodyTraced
import all Belay.Sqlite.Model.Resolution.Select.QueryTerms
import all Belay.Sqlite.Model.Resolution.Select.SimpleSelectLaws
import all Belay.Sqlite.Model.Resolution.Select.SubqueryShapes
import all Belay.Sqlite.Model.Resolution.Select.SyntaxEquality
public import Belay.Sqlite.Model.Resolution.Select.AggregateQueries
public import Belay.Sqlite.Model.Resolution.Select.Collations
public import Belay.Sqlite.Model.Resolution.Select.GroupAssociation
public import Belay.Sqlite.Model.Resolution.Select.OperandProjection
public import Belay.Sqlite.Model.Resolution.Select.QueryBodyArmsLaws
public import Belay.Sqlite.Model.Resolution.Select.QueryBodyTraced
public import Belay.Sqlite.Model.Resolution.Select.SimpleSelectLaws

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

end Belay.Sqlite.Model
