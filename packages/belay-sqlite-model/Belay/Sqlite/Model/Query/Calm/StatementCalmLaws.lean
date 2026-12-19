module

public import Belay.Sqlite.Model.Expressions.RowwiseLaws
public import Belay.Sqlite.Model.Forms.Exec
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.SimpleQueryAppendLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import Belay.Sqlite.Model.Resolution.Write.BackfillLaws
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.SimpleQueryAppendLaws

public section

set_option doc.verso true

/-! Statements whose expressions cannot fail or observe counters or the clock. -/

namespace Belay.Sqlite.Model.Resolved

/-- A calm expression: none of its parts is a fallible call ({name}`Expr.isFallibleCall`), a read
of the clock ({name}`Expr.readsClockHere`) or a call of a counter function
({name}`Expr.readsCounterHere`). For example, a comparison of a column with a literal is calm, and
{lit}`abs(x)` is not, because {lit}`abs` can fail. -/
def Expr.Calm (expression : Expr) : Prop :=
  expression.any Expr.isFallibleCall = false ∧ expression.any Expr.readsClockHere = false ∧
    ∀ kind, expression.any (Expr.readsCounterHere kind) = false

/-- A calm statement: every expression that its evaluation reads is calm
({name}`Expr.Calm`, {name}`Statement.clockExpressions`). A statement without expressions is calm. -/
def Statement.Calm (statement : Statement) : Prop :=
  ∀ expression ∈ statement.clockExpressions, expression.Calm

/-- For every calm statement of a query with subqueries, the expressions of the query have no
fallible call. Proof sketch: the expressions of the query are among those of the statement. -/
theorem Statement.Calm.query_plain {query : Query} {subqueries : List Query} (calm : (Statement.query query subqueries).Calm) :
    query.expressions.all (!·.any Expr.isFallibleCall) = true := by
  simp only [List.all_eq_true, Bool.not_eq_true']
  exact fun expression member => (calm expression (by simp [Statement.clockExpressions_query, member])).1

/-- For every calm statement of a query with subqueries, the expressions of each subquery have no
fallible call. Proof sketch: the expressions of a subquery are among those of the statement
({name}`Statement.clockExpressions`). -/
theorem Statement.Calm.subquery_plain {query : Query} {subqueries : List Query}
    (calm : (Statement.query query subqueries).Calm) {inner : Query} (member : inner ∈ subqueries) :
    inner.expressions.all (!·.any Expr.isFallibleCall) = true := by
  simp only [List.all_eq_true, Bool.not_eq_true']
  intro expression inside
  have present : expression ∈ (Statement.query query subqueries).clockExpressions := by
    simp only [Statement.clockExpressions_query, List.mem_append, List.mem_flatMap]
    exact .inr ⟨inner, member, inside⟩
  exact (calm expression present).1

/-- For every calm statement of a query with subqueries, the model's check of the subqueries
({name}`subqueriesPlain`) passes for the subqueries that are no term of a compound. Proof sketch:
the nested subqueries are among the subqueries of the statement, whose expressions are calm
({name}`Statement.Calm.subquery_plain`). -/
theorem Statement.Calm.subqueries_plain {query : Query} {subqueries : List Query}
    (calm : (Statement.query query subqueries).Calm) : subqueriesPlain (query.nestedSubqueries subqueries) = true := by
  have each : ∀ inner ∈ subqueries, inner.expressions.all (!·.any Expr.isFallibleCall) = true :=
    fun inner member => calm.subquery_plain member
  unfold Query.nestedSubqueries
  split
  · exact List.all_eq_true.mpr each
  · exact List.all_eq_true.mpr fun inner member => each inner (by
      obtain ⟨⟨_, index⟩, kept, rfl⟩ := List.mem_map.mp member
      exact List.fst_mem_of_mem_zipIdx (List.mem_filter.mp kept).1)

/-- No subquery can introduce a non-plain operation in an empty list.
Proof sketch: reduce the empty list test. -/
theorem subqueriesPlain_nil : subqueriesPlain [] = true := by rfl

/-! Statements whose expressions never observe counters or the clock. -/

/-- A quiet expression: none of its parts is a read of the clock ({name}`Expr.readsClockHere`) or a
call of a counter function ({name}`Expr.readsCounterHere`). A call of {lit}`abs` is quiet and not calm
({name}`Expr.Calm`), because {lit}`abs` can fail. -/
def Expr.Quiet (expression : Expr) : Prop :=
  expression.any Expr.readsClockHere = false ∧ ∀ kind, expression.any (Expr.readsCounterHere kind) = false

/-- A quiet statement: every expression that its evaluation reads is quiet ({name}`Expr.Quiet`,
{name}`Statement.clockExpressions`). A statement without expressions is quiet. -/
def Statement.Quiet (statement : Statement) : Prop :=
  ∀ expression ∈ statement.clockExpressions, expression.Quiet

/-- Every calm expression is quiet. Proof sketch: calm is the three conditions, and quiet is the last two. -/
theorem Expr.Calm.quiet {expression : Expr} (calm : expression.Calm) : expression.Quiet := ⟨calm.2.1, calm.2.2⟩

/-- Every calm statement is quiet. Proof sketch: {name}`Expr.Calm.quiet` for each expression. -/
theorem Statement.Calm.quiet {statement : Statement} (calm : statement.Calm) : statement.Quiet :=
  fun expression member => (calm expression member).quiet

/-- No expression of a quiet statement observes the clock.
Proof sketch: use the first component of expression quietness. -/
theorem Statement.Quiet.clockFree {statement : Statement} (quiet : statement.Quiet) :
    ∀ expression ∈ statement.clockExpressions, expression.readsClock = false := by
  intro expression member
  rw [Expr.readsClock_eq]
  exact (quiet expression member).1

/-- No expression of a quiet statement observes any counter.
Proof sketch: use the second component for each kind in the statement filter. -/
theorem Statement.Quiet.counterFree {statement : Statement} (quiet : statement.Quiet) :
    statement.counterReads = [] :=
  Statement.counterReads_nil fun expression member => (quiet expression member).2

/-! The calm expressions that a query condition uses (ADR 0017, S4): a column, a literal and a
parameter are calm, and so is a comparison, {lit}`AND`, {lit}`OR`, {lit}`NOT` or {lit}`IS NULL` of
calm expressions, and so is a subquery expression. A calm expression has no fallible call, no clock read
and no counter read. -/

/-- A column is calm. Proof sketch: the column is no fallible call, no clock read and no counter
call. -/
theorem Expr.calm_column (position : Nat) : (Expr.column position).Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.column position)
  simp [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step]

/-- A literal is calm. Proof sketch: as {name}`Expr.calm_column`. -/
theorem Expr.calm_literal (value : Value) : (Expr.literal value).Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.literal value)
  simp [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step]

/-- A parameter is calm. Proof sketch: as {name}`Expr.calm_column`. -/
theorem Expr.calm_parameter (number : Nat) : (Expr.parameter number).Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.parameter number)
  simp [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step]

/-- A comparison is calm exactly when both operands are calm. Proof sketch: the comparison is no
fallible call, no clock read and no counter call itself, so the tests on it reduce to the tests
on its operands. -/
theorem Expr.calm_compare (operator : Comparison) (affinity : Option Affinity) (left right : Expr)
    (collation : Collation) :
    (Expr.compare operator affinity left right collation).Calm ↔ left.Calm ∧ right.Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.compare operator affinity left right collation)
  simp only [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step,
    Bool.false_or, Bool.or_eq_false_iff]
  grind

/-- {lit}`AND` is calm exactly when both operands are calm. Proof sketch: as
{name}`Expr.calm_compare`. -/
theorem Expr.calm_and (left right : Expr) : (Expr.and left right).Calm ↔ left.Calm ∧ right.Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.and left right)
  simp only [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step,
    Bool.false_or, Bool.or_eq_false_iff]
  grind

/-- {lit}`OR` is calm exactly when both operands are calm. Proof sketch: as
{name}`Expr.calm_compare`. -/
theorem Expr.calm_or (left right : Expr) : (Expr.or left right).Calm ↔ left.Calm ∧ right.Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.or left right)
  simp only [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step,
    Bool.false_or, Bool.or_eq_false_iff]
  grind

/-- {lit}`NOT` is calm exactly when its operand is calm. Proof sketch: as
{name}`Expr.calm_compare`. -/
theorem Expr.calm_not (operand : Expr) : (Expr.not operand).Calm ↔ operand.Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.not operand)
  simp only [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step,
    Bool.false_or]

/-- {lit}`IS NULL` is calm exactly when its operand is calm. Proof sketch: as
{name}`Expr.calm_compare`. -/
theorem Expr.calm_isNull (operand : Expr) (negated : Bool) : (Expr.isNull operand negated).Calm ↔ operand.Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.isNull operand negated)
  simp only [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step,
    Bool.false_or]

/-- {lit}`EXISTS (q)` is calm. Proof sketch: it is no fallible call, no clock read and no counter call; the
subquery is a statement of its own, whose expressions the calm statement checks. -/
theorem Expr.calm_exists (index : Nat) : (Expr.exists index).Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.exists index)
  simp [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step]

/-- A scalar subquery is calm. Proof sketch: as {name}`Expr.calm_exists`. -/
theorem Expr.calm_subquery (index : Nat) : (Expr.subquery index).Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.subquery index)
  simp [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step]

/-- {lit}`x [NOT] IN (q)` is calm exactly when its operand is calm. Proof sketch: as
{name}`Expr.calm_not`. -/
theorem Expr.calm_inQuery (operand : Expr) (index : Nat) (affinity : Option Affinity) (collation : Collation)
    (negated : Bool) : (Expr.inQuery operand index affinity collation negated).Calm ↔ operand.Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.inQuery operand index affinity collation negated)
  simp only [Expr.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step,
    Bool.false_or]

/-! When arguments and scalar calls are calm. -/

/-- Calm arguments of a call: no argument has a fallible call, a clock read or a counter call
in any of its parts, as {name}`Expr.Calm` says of an expression. -/
def Arguments.Calm (arguments : Arguments) : Prop :=
  arguments.any Expr.isFallibleCall = false ∧ arguments.any Expr.readsClockHere = false ∧
    ∀ kind, arguments.any (Expr.readsCounterHere kind) = false

/-- A call of a scalar function is calm exactly when the function cannot fail
({name}`ScalarFunction.canFail`) and its arguments are calm. {lit}`iif`, and so {lit}`CASE`, cannot
fail. Proof sketch: the call is a fallible call exactly when the function can fail, and it is no
clock read or counter call. -/
theorem Expr.calm_scalar (function : ScalarFunction) (arguments : Arguments) :
    (Expr.scalar function arguments).Calm ↔ function.canFail = false ∧ arguments.Calm := by
  have step (test : Expr → Bool) := Expr.any_step test (Expr.scalar function arguments)
  simp only [Expr.Calm, Arguments.Calm, step, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step,
    Bool.false_or, Bool.or_eq_false_iff]
  grind

/-! Row-wise expressions and the Boolean test for calm expressions. -/

/-- Every row-wise expression is calm ({name}`Expr.Calm`): it has no fallible call, reads no clock and calls
no counter function. Proof sketch: induction over the expression; the parts of each form are calm. -/
theorem Expr.Rowwise.calm {expression : Expr} (rowwise : expression.Rowwise) : expression.Calm := by
  induction rowwise with
  | column => exact Expr.calm_column _
  | literal => exact Expr.calm_literal _
  | parameter => exact Expr.calm_parameter _
  | compare | and | or | not | isNull =>
    refine ⟨?_, ?_, fun kind => ?_⟩ <;>
      rw [Expr.any_step] <;>
      simp_all [Expr.Calm, Expr.isFallibleCall_step, Expr.readsClockHere_step, Expr.readsCounterHere_step]

/-- Whether a resolved expression is calm by its form: it has no fallible call, no read of the clock and
no call of a counter function ({name}`Expr.Calm` as a computation). -/
def Expr.calmCheck (expression : Expr) : Bool :=
  !expression.any Expr.isFallibleCall && !expression.any Expr.readsClockHere && !expression.any Expr.isCounter

/-- For every expression that passes {name}`Expr.calmCheck`, the expression is calm. Proof sketch: a node
that calls a counter function of some kind is a counter node ({name}`Expr.any_mono`). -/
theorem Expr.calm_of_calmCheck {expression : Expr} (checked : expression.calmCheck = true) : expression.Calm := by
  simp only [Expr.calmCheck, Bool.and_eq_true, Bool.not_eq_true'] at checked
  refine ⟨checked.1.1, checked.1.2, fun kind => ?_⟩
  cases found : expression.any (Expr.readsCounterHere kind)
  · rfl
  · have counter := Expr.any_mono _ Expr.isCounter (Expr.isCounter_of_readsCounterHere kind) expression found
    rw [checked.2] at counter
    cases counter

/-! A read of one table is calm when its expressions are (ADR 0017, S6). A calm statement reads no clock
and no counter and calls no function that can fail, so its step gives the one output that the model gives
for its rows. -/

/-- For every table position, optional filter, result columns and names: if every expression of the
filter and every scalar result column is calm ({name}`Expr.Calm`), and no result column has an operand
other than its scalar (an aggregate column has operands), then the statement of the simple query of that
table, with no subquery, is calm. Plain words: a one-table read with calm parts is calm. Proof sketch:
the expressions of the statement are the filter, the scalar columns and the operands of the columns; the
source of a table has none. -/
theorem Statement.simpleTable_calm (position : Nat) (filter : Option Expr) (columns : List Output)
    (names : List String)
    (calm : ∀ expression ∈ filter.toList ++ columns.flatMap Output.scalars, expression.Calm)
    (scalar : ∀ column ∈ columns, column.operands = []) :
    (Statement.query (Query.simple [QuerySource.first position] filter columns names) []).Calm := by
  intro expression member
  simp only [Statement.clockExpressions_query, Query.simple_expressions,
    QuerySource.first_expressions, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, List.mem_flatMap] at member
  apply calm
  simp only [List.mem_append, List.mem_flatMap]
  rcases member with member | member | ⟨column, columnMember, member⟩
  · exact Or.inl member
  · exact Or.inr member
  · rw [scalar column columnMember] at member
    simp at member

/-- For every table position, optional filter, column position and names: if every expression of the
filter is calm, the statement of the simple query that reads the one column at that position of the table,
with no subquery, is calm. Plain words: a one-column read of one table with a calm {lit}`WHERE` is calm.
Proof sketch: {name}`Statement.simpleTable_calm`; a column is calm ({name}`Expr.calm_column`) and has no
other operand. -/
theorem Statement.simpleColumn_calm (position : Nat) (filter : Option Expr) (index : Nat) (names : List String)
    (calm : ∀ expression ∈ filter.toList, expression.Calm) :
    (Statement.query (Query.simple [QuerySource.first position] filter [.scalar (.column index)] names) []).Calm := by
  apply Statement.simpleTable_calm
  · intro expression member
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Output.scalar_parts, List.mem_append,
      List.mem_singleton] at member
    rcases member with member | rfl
    · exact calm expression member
    · exact Expr.calm_column index
  · intro column member
    cases List.mem_singleton.mp member
    exact (Output.scalar_parts _).2

/-- For every aggregate-free result column list whose columns read only columns below a width, no column
has an operand other than its scalar. Proof sketch: a column that reads below a width is scalar, and a
scalar has no operands. -/
theorem Output.operands_of_readsBelow {width : Nat} {column : Output} (below : column.readsBelow width = true) :
    column.operands = [] := by
  cases column with
  | scalar term => exact (Output.scalar_parts _).2
  | aggregate function => simp [Output.readsBelow] at below

/-- Renaming projected columns preserves calmness.
Proof sketch: both queries have exactly the same clock expressions. -/
theorem Statement.Calm.simple_names {sources : List QuerySource} {filter : Option Expr}
    {columns : List Output} {names : List String}
    (calm : (Statement.query (Query.simple sources filter columns names) []).Calm) (other : List String) :
    (Statement.query (Query.simple sources filter columns other) []).Calm := by
  simpa only [Statement.Calm, Statement.clockExpressions_query, Query.simple_expressions] using calm

end Belay.Sqlite.Model.Resolved
