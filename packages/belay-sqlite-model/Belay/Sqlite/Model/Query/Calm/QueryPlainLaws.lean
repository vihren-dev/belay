module

import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Expressions.StructureLaws
import Belay.Sqlite.Model.Resolution.Select.QueryExpressionsLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryLaws
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryRun

public import Belay.Sqlite.Model.Query.Calm.JsonReady
import all Belay.Sqlite.Model.Query.Calm.JsonReady

public section

set_option doc.verso true

/-! Laws of a query without a fallible call: no expression of it has a fault, and no call of
it may fail, in a context whose subqueries have no fault. {lit}`SqlLaws` uses them for a
statement that writes nothing. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every context, rows and query without a fallible call in any of its expressions
({name}`Query.expressions`), whose expressions have no fault over the empty row and over each of the rows,
no call of the query may fail over the rows in the context ({name}`Query.mayFail`). Proof sketch: each
expression that {name}`Query.mayFail` evaluates is one of {name}`Query.expressions`, over a row
that is the empty row or one of the rows ({name}`mem_filtered`), so the hypothesis gives it no fault. -/
theorem Query.mayFail_of_faultless (context : EvalContext) (query : Query) (rows : List (List Value))
    (plain : query.expressions.all (!·.any Expr.isFallibleCall) = true)
    (faultless : ∀ row ∈ [] :: rows, ∀ expression ∈ query.expressions, (expression.evaluate context row).2 = .none) :
    query.mayFail context rows = false := by
  have inRows : ∀ row ∈ filtered context query rows ++ (if query.aggregate then [[]] else []), row ∈ [] :: rows := by
    intro row member
    rcases List.mem_append.mp member with kept | extra
    · exact List.mem_cons_of_mem _ ((mem_filtered context query rows row).mp kept).1
    · split at extra
      · simp_all
      · simp_all
  simp only [List.all_eq_true, Bool.not_eq_true'] at plain
  unfold Query.mayFail anyMayFail
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, List.any_eq_false, Bool.not_eq_true]
  refine ⟨.inr fun expression member => plain expression member, fun row member expression inside => ?_,
    fun row member expression inside => ?_⟩
  · simp [Expr.mayFailOn_eq, faultless row member expression (by simp_all [Query.expressions_eq])]
  · simp [Expr.mayFailOn_eq, faultless row (inRows row member) expression (by simp_all [Query.expressions_eq])]

/-- For every context, rows and query whose expressions have no fault over the empty row and over each of the rows,
{name}`Query.mustFail` is false for the query: it detects no failure. It does not say that the query cannot overflow
an aggregate or fail in a window. Proof sketch: each expression that
{name}`Query.mustFail` tests is one of {name}`Query.expressions`, over a row of the rows, and an expression without
fault does not fail ({name}`Expr.mustFailOn`). -/
theorem Query.mustFail_of_faultless (context : EvalContext) (query : Query) (rows : List (List Value))
    (faultless : ∀ row ∈ [] :: rows, ∀ expression ∈ query.expressions, (expression.evaluate context row).2 = .none) :
    query.mustFail context rows = false := by
  unfold Query.mustFail
  simp only [Bool.and_eq_false_iff, List.any_eq_false, Bool.not_eq_true, Bool.or_eq_false_iff]
  refine .inr fun row member => ?_
  have quietly : ∀ expression ∈ query.expressions, expression.mustFailOn context row = false := fun expression member' => by
    simp [Expr.mustFailOn_eq, faultless row (List.mem_cons_of_mem _ member) expression member']
  refine ⟨?_, .inr ⟨fun expression member => quietly expression ?_, .inr fun expression member => quietly expression ?_⟩⟩
  · cases found : query.filter with
    | none => rfl
    | some condition => simpa using quietly condition (by simp [Query.expressions_eq, found])
  · simp only [List.mem_flatMap] at member
    simp [Query.expressions_eq, Query.keptExpressions_eq, List.mem_flatMap, member]
  · simp only [List.mem_flatMap] at member
    simp [Query.expressions_eq, Query.keptExpressions_eq, List.mem_flatMap, member]

/-- Faultless run rule: for every context, query that is no compound and has no window parameter,
and rows, when no expression of the query has a fallible call, its expressions have no fault over
the empty row and over each of the rows, it has no failing aggregate over the rows
({name}`Query.fails`), the run of the query ({name}`Query.run`) gives its result rows, no fault, no
overflow and no window mismatch. A query without aggregation has no failing aggregate. A
{lit}`DISTINCT` whose kept records depend on the plan gives no fault. Proof sketch: the window binds
to the query ({name}`Query.bindWindow_literal`), and expressions without a fault give no certain or
possible failure ({name}`Query.mustFail_of_faultless`, {name}`Query.mayFail_of_faultless`). -/
theorem Query.run_of_faultless (context : EvalContext) {query : Query} (single : query.compound = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (plain : query.expressions.all (!·.any Expr.isFallibleCall) = true) {rows : List (List Value)}
    (faultless : ∀ row ∈ [] :: rows, ∀ expression ∈ query.expressions, (expression.evaluate context row).2 = .none)
    (noOverflow : query.fails context rows = false) :
    query.run context rows =
      { rows := query.results context rows, fault := .none, overflow := false, mismatch := false } := by
  unfold Query.run
  simp [single, Query.bindWindow_literal context.parameters query limitParameter offsetParameter,
    Query.mustFail_of_faultless context query rows faultless,
    Query.mayFail_of_faultless context query rows plain faultless, noOverflow]

/-- Quiet run rule: {name}`Query.run_of_faultless` in a context satisfying
{name}`EvalContext.Quiet` and {name}`EvalContext.Certain`. Proof sketch:
{name}`Expr.fault_of_plain` gives each expression no fault. -/
theorem Query.run_quiet (context : EvalContext) (quiet : context.Quiet)
    (certain : context.Certain) {query : Query}
    (single : query.compound = none) (limitParameter : query.limitParameter = none)
    (offsetParameter : query.offsetParameter = none)
    (plain : query.expressions.all (!·.any Expr.isFallibleCall) = true) {rows : List (List Value)}
    (noOverflow : query.fails context rows = false) :
    query.run context rows =
      { rows := query.results context rows, fault := .none, overflow := false, mismatch := false } := by
  refine Query.run_of_faultless context single limitParameter offsetParameter plain
    (fun row _ expression member => ?_) noOverflow
  simp only [List.all_eq_true, Bool.not_eq_true'] at plain
  exact Expr.fault_of_plain context quiet certain row expression (plain expression member)

/-- A test of expressions that never fail is false for every row list.
Proof sketch: reduce both existential list tests. -/
theorem anyMayFail_of_safe (context : EvalContext) (rows : List (List Value)) (expressions : List Expr)
    (safe : ∀ row expression, expression ∈ expressions → expression.mayFailOn context row = false) :
    anyMayFail context rows expressions = false := by
  unfold anyMayFail
  apply List.any_eq_false.mpr
  intro row _ failed
  obtain ⟨expression, member, fails⟩ := List.any_eq_true.mp failed
  simp [safe row expression member] at fails

/-- An empty RETURNING clause has no expressions. Proof sketch: map over the empty list. -/
theorem returningExpressions_nil : returningExpressions [] = [] := by rfl

/-- No expression can fail in absent conflict and RETURNING clauses.
Proof sketch: reduce the empty checks. -/
theorem upsertJsonReady_empty : upsertJsonReady [] [] = true := by rfl

/-- A row-wise safety check suffices for the supplied set of input rows.
Proof sketch: reduce the outer search to the supplied checks. -/
theorem anyMayFail_of_rows {context : EvalContext} {rows : List (List Value)} {expressions : List Expr}
    (safe : ∀ row ∈ rows, expressions.any (·.mayFailOn context row) = false) :
    anyMayFail context rows expressions = false := by
  unfold anyMayFail
  exact List.any_eq_false.mpr fun row mem => by rw [safe row mem]; decide

end Belay.Sqlite.Model.Resolved
