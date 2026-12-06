import Belay.Sqlite.Model.Queries.Evaluation.QueryRun
import Belay.Sqlite.Model.Queries.Evaluation.QueryLaws

set_option doc.verso true

/-! Laws of a query without a fallible call: no expression of it has a fault, and no call of
it may fail, in a context whose subqueries have no fault. {lit}`SqlLaws` uses them for a
statement that writes nothing. -/

namespace Belay.Sqlite.Model.Resolved

/-- For the given outer row, every subquery index gives a faultless run. -/
def EvalContext.QuietAt (context : EvalContext) (row : List Value) : Prop :=
  ∀ index, (context.subqueries index row).fault = .none

/-- For the given outer row, every subquery index gives a certain first value and a
certain multiset of first-column values, as in {name}`EvalContext.Certain`. -/
def EvalContext.CertainAt (context : EvalContext) (row : List Value) : Prop :=
  ∀ index, (context.subqueries index row).firstCertain = true ∧
    (context.subqueries index row).rowsCertain = true

/-- A quiet context is quiet at each row. Apply the premise to that row. -/
theorem EvalContext.Quiet.at {context : EvalContext} (quiet : context.Quiet) (row : List Value) :
    context.QuietAt row := fun index => quiet index row

/-- A certain context is certain at each row. Apply the premise to that row. -/
theorem EvalContext.Certain.at {context : EvalContext} (certain : context.Certain)
    (row : List Value) : context.CertainAt row := fun index => certain index row

/-- If the row satisfies {name}`EvalContext.QuietAt` and {name}`EvalContext.CertainAt`,
each expression without a fallible call at any depth evaluates without a fault on the row.
Proof sketch: induct on the expression and its arguments. The premises settle the subquery
reads. A scalar call that cannot fail gives a value by {name}`ScalarFunction.apply_ok`. -/
theorem Expr.fault_of_plain_at (context : EvalContext) (row : List Value)
    (quiet : context.QuietAt row) (certain : context.CertainAt row) (expression : Expr)
    (plain : expression.any Expr.isFallibleCall = false) :
    (expression.evaluate context row).2 = .none := by
  induction expression using Expr.rec
    (motive_2 := fun arguments => arguments.any Expr.isFallibleCall = false → (arguments.evaluate context row).2 = .none) <;>
    simp_all [Expr.any, Arguments.any, Expr.isFallibleCall, Expr.evaluate, Arguments.evaluate, Fault.join, Fault.soften,
      EvalContext.QuietAt, EvalContext.CertainAt]
  case scalar function arguments ih =>
    have safe := plain.1
    have quiet := ih
    cases function
    case iif =>
      cases arguments with
      | nil => simp [Expr.evaluate]
      | cons head tail =>
        simp only [Arguments.evaluate] at quiet
        simp only [Expr.evaluate]
        rcases first : (head.evaluate context row).2 with _ | _ | _ <;>
          rcases later : (tail.evaluate context row).2 with _ | _ | _ <;>
          simp_all [Fault.join, Fault.soften]
    all_goals
      obtain ⟨value, ok⟩ := ScalarFunction.apply_ok _ (arguments.evaluate context row).1 safe
      simp [Expr.evaluate, ok, quiet, Fault.join, Fault.ofFunction]

/-- For every context satisfying {name}`EvalContext.Quiet` and {name}`EvalContext.Certain`, each
row and expression without a fallible call at any depth ({name}`Expr.isFallibleCall`, {name}`Expr.any`),
the fault of the expression over the row in the context is {lean}`Fault.none`. Proof sketch:
{name}`Expr.fault_of_plain_at`, for a context that is quiet at every row. -/
theorem Expr.fault_of_plain (context : EvalContext) (quiet : context.Quiet)
    (certain : context.Certain) (row : List Value) (expression : Expr)
    (plain : expression.any Expr.isFallibleCall = false) : (expression.evaluate context row).2 = .none :=
  Expr.fault_of_plain_at context row (quiet.at row) (certain.at row) expression plain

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
  · simp [Expr.mayFailOn, faultless row member expression (by simp_all [Query.expressions])]
  · simp [Expr.mayFailOn, faultless row (inRows row member) expression (by simp_all [Query.expressions])]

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
    simp [Expr.mustFailOn, faultless row (List.mem_cons_of_mem _ member) expression member']
  refine ⟨?_, .inr ⟨fun expression member => quietly expression ?_, .inr fun expression member => quietly expression ?_⟩⟩
  · cases found : query.filter with
    | none => rfl
    | some condition => simpa using quietly condition (by simp [Query.expressions, found])
  · simp only [List.mem_flatMap] at member
    simp [Query.expressions, Query.keptExpressions, List.mem_flatMap, member]
  · simp only [List.mem_flatMap] at member
    simp [Query.expressions, Query.keptExpressions, List.mem_flatMap, member]

/-- For every context satisfying {name}`EvalContext.Quiet` and {name}`EvalContext.Certain`, all rows
and every query without a fallible call in any of its expressions ({name}`Query.expressions`),
no call of the query may fail over the rows in the context ({name}`Query.mayFail`). Proof sketch:
{name}`Query.mayFail_of_faultless`, with {name}`Expr.fault_of_plain` for the fault of each
expression. -/
theorem Query.mayFail_of_plain (context : EvalContext) (quiet : context.Quiet)
    (certain : context.Certain) (query : Query) (rows : List (List Value))
    (plain : query.expressions.all (!·.any Expr.isFallibleCall) = true) : query.mayFail context rows = false := by
  refine Query.mayFail_of_faultless context query rows plain fun row _ expression member => ?_
  simp only [List.all_eq_true, Bool.not_eq_true'] at plain
  exact Expr.fault_of_plain context quiet certain row expression (plain expression member)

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

end Belay.Sqlite.Model.Resolved
