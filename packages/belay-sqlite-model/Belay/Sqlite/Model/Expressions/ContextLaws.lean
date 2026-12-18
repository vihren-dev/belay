module

public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Expressions.InValueLaws
public import Belay.Sqlite.Model.Expressions.Operations
public import Belay.Sqlite.Model.Forms.Exec
public import Belay.Sqlite.Model.Values.Exec
import Belay.Sqlite.Model.Forms.FormLaws
import all Belay.Sqlite.Model.Expressions.EvaluationLaws
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.InValueLaws
import all Belay.Sqlite.Model.Expressions.Operations
import all Belay.Sqlite.Model.Expressions.StructureLaws

public section

set_option doc.verso true

/-! Context operations shared by expression and query proofs. -/

namespace Belay.Sqlite.Model

/-- For every index and position, positions before the index stay fixed and the rest
decrease by one with natural number subtraction. Proof sketch: unfold {name}`dropPosition`. -/
theorem dropPosition_eq (index position : Nat) :
    dropPosition index position = if position < index then position else position - 1 := by rfl

namespace Resolved

/-- For the given context: the results of each subquery do not depend on the outer row. The
plain context of a clock value ({name}`EvalContext.plain`), in which key terms and filters are
evaluated, satisfies it. -/
def EvalContext.RowFree (context : EvalContext) : Prop :=
  ∀ index row other, context.subqueries index row = context.subqueries index other

/-- For every clock value, the plain context of the clock value satisfies
{name}`EvalContext.RowFree`: each subquery gives no rows for every outer row. Proof sketch: the
definition. -/
theorem EvalContext.plain_rowFree (clock : Int) : (EvalContext.plain clock).RowFree := fun _ _ _ => rfl

/-- Replacing parameters and counters keeps subqueries independent of the outer row.
Proof sketch: both contexts have the same subquery answers. -/
theorem EvalContext.RowFree.withBindings {context : EvalContext} (free : context.RowFree)
    (parameters : List Value) (counters : Counters) :
    ({ context with parameters, counters } : EvalContext).RowFree := free

/-- The context with the given results for the subqueries, by index, for every outer row; the other
fields are those of the context. An index past the list gives no row and no fault. For example,
{lit}`context.withRuns [run]` serves subquery 0 with {lit}`run`. -/
def EvalContext.withRuns (context : EvalContext) (runs : List SubqueryRun) : EvalContext :=
  { context with subqueries := fun index _ => (runs[index]?).getD { rows := [], fault := .none } }

/-- For every context, list of results, index and outer row, subquery {lit}`index` of the context with the results is
the result at that index of the list, or no row and no fault past the list. Proof sketch: the definition
computes. -/
theorem EvalContext.withRuns_subqueries (context : EvalContext) (runs : List SubqueryRun) (index : Nat) (outer : List Value) :
    (context.withRuns runs).subqueries index outer = (runs[index]?).getD { rows := [], fault := .none } := by rfl

/-- For every context and list of results, the values bound to the parameters of the context with the results are
those of the context. Proof sketch: the definition computes. -/
theorem EvalContext.withRuns_parameters (context : EvalContext) (runs : List SubqueryRun) :
    (context.withRuns runs).parameters = context.parameters := by rfl

/-- The result of a subquery with its first row marked certain. A scalar subquery reads that mark; {lit}`EXISTS` and
{lit}`IN` do not. -/
def SubqueryRun.certainFirst (run : SubqueryRun) : SubqueryRun := { run with firstCertain := true }

/-- For every result, marking its first row certain keeps its rows. Proof sketch: the definition computes. -/
@[simp] theorem SubqueryRun.certainFirst_rows (run : SubqueryRun) : run.certainFirst.rows = run.rows := by rfl

/-- For every result, marking its first row certain keeps its fault. Proof sketch: the definition computes. -/
@[simp] theorem SubqueryRun.certainFirst_fault (run : SubqueryRun) : run.certainFirst.fault = run.fault := by rfl

/-- For every result, marking its first row certain keeps the certainty of its rows. Proof sketch: the definition
computes. -/
@[simp] theorem SubqueryRun.certainFirst_rowsCertain (run : SubqueryRun) : run.certainFirst.rowsCertain = run.rowsCertain := by rfl

/-- For every result, marking its first row certain makes the first row certain. Proof sketch: the definition
computes. -/
@[simp] theorem SubqueryRun.certainFirst_firstCertain (run : SubqueryRun) : run.certainFirst.firstCertain = true := by rfl

/-- The context of fixed runs replaces only the subquery callback. Proof sketch:
expand the record update in {name}`EvalContext.withRuns`. -/
theorem EvalContext.withRuns_eq (context : EvalContext) (runs : List SubqueryRun) :
    context.withRuns runs =
      { context with subqueries := fun index _ => (runs[index]?).getD { rows := [], fault := .none } } := by rfl

/-! Parameter bindings for calm queries without subqueries. -/

/-- The context in which a calm statement without subqueries evaluates its expressions: the clock
value 0, no counter, and the values bound to its parameters. -/
abbrev EvalContext.bound (parameters : List Value) : Resolved.EvalContext :=
  { Resolved.EvalContext.plain 0 with parameters }

/-- For every list of values, the values bound to the parameters of the context of the values are the values. Proof
sketch: the definition computes. -/
theorem EvalContext.bound_parameters (parameters : List Value) :
    (Resolved.EvalContext.bound parameters).parameters = parameters := rfl

/-- For every list of parameters, the bound context gives a faultless run at every index
and outer row. Proof sketch: its subquery lookup returns the empty run by definition. -/
theorem EvalContext.bound_quiet (parameters : List Value) : (Resolved.EvalContext.bound parameters).Quiet :=
  fun _ _ => rfl

/-- Bound parameters preserve the certainty of every empty run. Proof sketch: both flags reduce to true. -/
theorem EvalContext.bound_certain (parameters : List Value) :
    (Resolved.EvalContext.bound parameters).Certain := fun _ _ => ⟨rfl, rfl⟩

/-- The context of bound values sets only the parameters of the plain context at
clock zero. Proof sketch: expand the parameter update. -/
theorem EvalContext.bound_eq (parameters : List Value) :
    Resolved.EvalContext.bound parameters = { Resolved.EvalContext.plain 0 with parameters } := by rfl

/-- A zero-clock context with no counter observations and the supplied bindings is the bound context.
Proof sketch: both records have the default counter view. -/
theorem EvalContext.plain_bound (parameters : List Value) :
    { Resolved.EvalContext.plain 0 with parameters, counters := {} } =
      Resolved.EvalContext.bound parameters := by rfl

/-- Bound values do not change subquery lookup. Proof sketch: each row gives the empty run. -/
theorem EvalContext.bound_rowFree (parameters : List Value) :
    (Resolved.EvalContext.bound parameters).RowFree := by
  rw [← Resolved.EvalContext.plain_bound]
  exact (Resolved.EvalContext.plain_rowFree 0).withBindings _ _

/-! Appending cells preserves expressions that read only the original row. -/

/-- For every context satisfying {name}`EvalContext.RowFree`, width, row at least that
wide, appended cells and expression whose columns are below the width: appending those cells
preserves its value/fault pair and JSON subtype. Proof sketch: the column bound preserves each read;
row-independent subqueries preserve every subquery observation. -/
theorem Expr.evaluate_append (context : EvalContext) (rowFree : context.RowFree) {width : Nat}
    (row extra : List Value) (wide : width ≤ row.length) (expression : Expr)
    (below : expression.any (Expr.isColumnFrom width) = false) :
    expression.evaluate context (row ++ extra) = expression.evaluate context row ∧
      expression.givesJson context (row ++ extra) = expression.givesJson context row := by
  apply Expr.evaluate_congr context context (row ++ extra) row (Expr.isColumnFrom width) _ expression below
  intro node allowed
  cases node
  case column position =>
    have inside : position < row.length := by
      simp only [Expr.isColumnFrom_step, ge_iff_le, decide_eq_false_iff_not, Nat.not_le] at allowed
      omega
    simp [Expr.ReadsAgree, List.getD_eq_getElem?_getD, List.getElem?_append_left inside]
  all_goals simp [Expr.ReadsAgree, fun index => rowFree index (row ++ extra) row]

/-- For every context whose subqueries do not depend on the outer row
({name}`EvalContext.RowFree`), width, row with at least that many cells, appended cells and
expression that reads only columns below the width ({name}`Expr.readsBelow`): the expression has
the same value ({name}`Expr.eval`) over the row with the cells appended as over the row. Proof
sketch: {name}`Expr.evaluate_append`. -/
theorem Expr.eval_append (context : EvalContext) (rowFree : context.RowFree) {width : Nat} (row extra : List Value)
    (wide : width ≤ row.length) {expression : Expr} (below : expression.readsBelow width = true) :
    expression.eval context (row ++ extra) = expression.eval context row := by
  unfold Expr.eval
  rw [(Expr.evaluate_append context rowFree row extra wide expression (by simpa [Expr.readsBelow_eq] using below)).1]

/-! Replacing unobserved subquery data preserves expression results and JSON subtype. -/

/-- For every context, row, replacement subquery function and expression: if each
indexed subquery run agrees at that row, replacement preserves the expression's value/fault
pair and JSON subtype. Fallible calls are allowed. Proof sketch: every primitive observation
agrees, so apply {name}`Expr.evaluate_congr`. -/
theorem Expr.evaluate_withSubqueries (context : EvalContext) (row : List Value)
    (other : Nat → List Value → SubqueryRun) (agree : ∀ index, context.subqueries index row = other index row)
    (expression : Expr) :
    expression.evaluate { context with subqueries := other } row = expression.evaluate context row ∧
      expression.givesJson { context with subqueries := other } row = expression.givesJson context row := by
  apply Expr.evaluate_congr _ _ row row (fun _ => false) _ expression (Expr.any_false expression)
  intro node _
  cases node <;> simp [Expr.ReadsAgree, ← agree]

/-- For every context, row and expression with no scalar subquery at any depth:
marking every subquery's first row certain preserves the value/fault pair and JSON subtype.
Fallible calls are allowed. Existence and membership do not inspect that certainty field. Proof sketch:
each admitted node observes the same data, then apply the shared evaluator theorem. -/
theorem Expr.evaluate_certainFirst (context : EvalContext) (row : List Value) (expression : Expr)
    (noScalar : expression.any (· matches .subquery _) = false) :
    expression.evaluate { context with subqueries := fun index outer => (context.subqueries index outer).certainFirst } row =
      expression.evaluate context row ∧
    expression.givesJson { context with subqueries := fun index outer => (context.subqueries index outer).certainFirst } row =
      expression.givesJson context row := by
  apply Expr.evaluate_congr _ _ row row (· matches .subquery _) _ expression noScalar
  intro node allowed
  cases node <;> simp_all [Expr.ReadsAgree, SubqueryRun.certainFirst]
  all_goals rfl

/-! Comparisons of a stored derived column against a probe (ADR 0017, S6). A migration adds a column,
stores in it the value of an expression of the old columns, and moves a lookup from the expression to the
stored column. The laws here are about one row: the comparison on the stored cell is the comparison on the
expression when the two comparisons give the same value for the computed value and the probe. The
laws make no claim about affinity or collation; the premise {lit}`agree` states exactly what must hold: the
comparison under the affinity and collation of the stored column and the comparison under those of the
expression give equal values. It fails for some pairs of expression and column. -/

/-- For every context that does not depend on the outer row, row, comparison with the stored column's
affinity and collation, comparison with the expression's affinity and collation, expression, probe that
reads only the old cells, value that the expression has on the row, and affinity of the stored column: if the
comparison of the stored cell with the probe gives the same value as the comparison of the computed value
with the probe, then the comparison {lit}`stored op probe` over the row with the stored cell appended gives the
value of the comparison {lit}`expression op probe` over the row. In plain words, moving a comparison from the
expression to its stored column changes no result, provided the two comparisons give equal values: the
stored cell against the probe under the affinity and collation of the stored column, and the computed value
against the probe under the affinity and collation of the expression. Here the stored cell is the computed
value after the affinity of the column ({name}`Value.store`), and its column position is the width of the
row. Proof sketch: the stored column reads the appended cell, the probe reads the same value over the longer row ({name}`Expr.eval_append`), and
{name}`Expr.eval_compare` turns both sides into the comparison of the premise. -/
theorem Expr.eval_compare_stored_left (context : EvalContext) (rowFree : context.RowFree) (row : List Value)
    (operator : Comparison) (storedAffinity affinity : Option Affinity) (storedCollation collation : Collation)
    (derived probe : Expr) (computed : Value) (cellAffinity : Affinity)
    (computes : derived.eval context row = computed) (probeBelow : probe.readsBelow row.length = true)
    (agree : compareValue operator storedAffinity storedCollation (Value.store cellAffinity computed)
        (probe.eval context row) =
      compareValue operator affinity collation computed (probe.eval context row)) :
    (Expr.compare operator storedAffinity (.column row.length) probe storedCollation).eval context
        (row ++ [Value.store cellAffinity computed]) =
      (Expr.compare operator affinity derived probe collation).eval context row := by
  have cell : (row ++ [Value.store cellAffinity computed]).getD row.length .null =
      Value.store cellAffinity computed := by
    simp [List.getD_eq_getElem?_getD]
  rw [Expr.eval_compare, Expr.eval_compare, Expr.eval_column, Expr.eval_append context rowFree row _
    (Nat.le_refl _) probeBelow, computes, cell]
  exact agree

/-- The same law with the probe on the left: for the same premises with the agreement stated for
{lit}`probe op stored`, the comparison {lit}`probe op stored` over the row with the stored cell appended gives
the value of the comparison {lit}`probe op expression` over the row. In plain words, the side of the
expression in the comparison does not matter. Proof sketch: as {name}`Expr.eval_compare_stored_left`. -/
theorem Expr.eval_compare_stored_right (context : EvalContext) (rowFree : context.RowFree) (row : List Value)
    (operator : Comparison) (storedAffinity affinity : Option Affinity) (storedCollation collation : Collation)
    (derived probe : Expr) (computed : Value) (cellAffinity : Affinity)
    (computes : derived.eval context row = computed) (probeBelow : probe.readsBelow row.length = true)
    (agree : compareValue operator storedAffinity storedCollation (probe.eval context row)
        (Value.store cellAffinity computed) =
      compareValue operator affinity collation (probe.eval context row) computed) :
    (Expr.compare operator storedAffinity probe (.column row.length) storedCollation).eval context
        (row ++ [Value.store cellAffinity computed]) =
      (Expr.compare operator affinity probe derived collation).eval context row := by
  have cell : (row ++ [Value.store cellAffinity computed]).getD row.length .null =
      Value.store cellAffinity computed := by
    simp [List.getD_eq_getElem?_getD]
  rw [Expr.eval_compare, Expr.eval_compare, Expr.eval_column, Expr.eval_append context rowFree row _
    (Nat.le_refl _) probeBelow, computes, cell]
  exact agree

/-- For every two values that TEXT affinity leaves unchanged ({name}`Value.store` with TEXT gives the
value itself), applying TEXT affinity to the operands of a comparison is the same as applying no affinity.
In plain words, a TEXT column does not change the comparison of NULL or text values with each other. Proof
sketch: the TEXT case of {name}`comparisonOperands` applies the store to both operands when one is text, and
the store is the identity on both. -/
theorem comparisonOperands_text_of_stored (left right : Value) (leftStored : Value.store .text left = left)
    (rightStored : Value.store .text right = right) :
    comparisonOperands (some .text) left right = comparisonOperands none left right := by
  simp [comparisonOperands, leftStored, rightStored]

/-! The value of an expression that does not read a column does not change when the column is dropped from
the row and every position after it moves down ({lit}`Expr.dropColumn`). DROP COLUMN removes one cell
from each row, and the CHECK constraints, the generated expressions, the key terms and the filter of an
index that survive the drop are evaluated over the shorter row (ADR 0019, D4). -/

/-- For every position of a cell and every index, a position different from the index finds, in the row without
the cell at the index, the cell that it found in the row. Proof sketch: {name}`List.getElem?_eraseIdx`
and a case split on the position against the index. -/
theorem dropPosition_getD (index position : Nat) (row : List Value) (other : position ≠ index) :
    ((row.eraseIdx index)[dropPosition index position]?).getD .null = (row[position]?).getD .null := by
  by_cases before : position < index
  · simp [dropPosition, before, List.getElem?_eraseIdx]
  · have after : index < position := by omega
    have : position - 1 ≥ index := by omega
    simp [dropPosition, before, List.getElem?_eraseIdx]
    simp only [show ¬(position - 1 < index) by omega, ↓reduceIte, Nat.sub_add_cancel (show 1 ≤ position by omega)]

/-- For every context whose subqueries do not depend on the outer row ({name}`EvalContext.RowFree`), index,
row and expression that does not read the column at the index ({name}`Expr.readsColumn`): the expression
with its positions changed ({name}`Expr.dropColumn`) has the same value and fault ({name}`Expr.evaluate`),
and the same JSON subtype ({name}`Expr.givesJson`), over the row without the cell at the index as the
expression has over the row. Proof sketch: induction over the mutual expression and argument types, as in
{name}`Expr.evaluate_append`; a column reads the cell that {name}`dropPosition_getD` gives, a subquery form
reads the same results for both rows, and every other node combines the values of its parts, which are
equal by induction. -/
theorem Expr.evaluate_dropColumn (context : EvalContext) (rowFree : context.RowFree) (index : Nat)
    (row : List Value) (expression : Expr) (free : expression.readsColumn index = false) :
    (expression.dropColumn index).evaluate context (row.eraseIdx index) = expression.evaluate context row ∧
      (expression.dropColumn index).givesJson context (row.eraseIdx index) = expression.givesJson context row := by
  induction expression using Expr.rec
    (motive_2 := fun arguments => arguments.any (Expr.isColumn index) = false →
      (arguments.dropColumn index).evaluate context (row.eraseIdx index) = arguments.evaluate context row ∧
        (arguments.dropColumn index).givesJson context (row.eraseIdx index) = arguments.givesJson context row ∧
        ∀ head tail, arguments = .cons head tail →
          (head.dropColumn index).evaluate context (row.eraseIdx index) = head.evaluate context row ∧
          (tail.dropColumn index).evaluate context (row.eraseIdx index) = tail.evaluate context row)
  case json function arguments ih =>
    rw [Expr.readsColumn_eq, Expr.any_step] at free
    have same := ih (by simpa [Expr.readsColumn_eq, Expr.isColumn_step] using free)
    refine ⟨by simp only [Expr.dropColumn, Expr.evaluate, same.1, same.2], ?_⟩
    have values := congrArg Prod.fst same.1
    cases function <;> try rfl
    rcases arguments with _ | ⟨json, _ | ⟨path, _ | ⟨_, _⟩⟩⟩ <;> try rfl
    simp only [Arguments.dropColumn, Arguments.evaluate, List.cons.injEq] at values
    simp only [Expr.dropColumn, Arguments.dropColumn, Expr.givesJson, values.1, values.2.1]
  case column position =>
    rw [Expr.readsColumn_eq, Expr.any_step] at free
    have other : position ≠ index := by simpa [Expr.readsColumn_eq, Expr.isColumn_step] using free
    simp [Expr.dropColumn, Expr.evaluate, Expr.givesJson, dropPosition_getD index position row other]
  case «exists» number => simp [Expr.dropColumn, Expr.evaluate, Expr.givesJson, rowFree number (row.eraseIdx index) row]
  case subquery number => simp [Expr.dropColumn, Expr.evaluate, Expr.givesJson, rowFree number (row.eraseIdx index) row]
  case inQuery operand number affinity collation negated ih =>
    rw [Expr.readsColumn_eq, Expr.any_step] at free
    have same := ih (by simpa [Expr.readsColumn_eq, Expr.isColumn_step] using free)
    simp [Expr.dropColumn, Expr.evaluate, Expr.givesJson, rowFree number (row.eraseIdx index) row, same.1]
  case scalar function arguments ih =>
    rw [Expr.readsColumn_eq, Expr.any_step] at free
    have same := ih (by simpa [Expr.readsColumn_eq, Expr.isColumn_step] using free)
    cases function
    case iif =>
      rcases arguments with _ | ⟨condition, rest⟩
      · simp [Expr.dropColumn, Arguments.dropColumn, Expr.evaluate, Expr.givesJson]
      · have parts := same.2.2 condition rest rfl
        simp [Expr.dropColumn, Arguments.dropColumn, Expr.evaluate, Expr.givesJson, parts.1, parts.2]
    all_goals simp [Expr.dropColumn, Expr.evaluate, Expr.givesJson, same.1]
  all_goals try rw [Expr.readsColumn_eq, Expr.any_step] at free
  all_goals simp_all [Expr.readsColumn_eq, Arguments.any_cons, Arguments.any_nil, Expr.isColumn_step, Expr.dropColumn, Arguments.dropColumn,
      Expr.evaluate, Arguments.evaluate, Expr.givesJson, Arguments.givesJson]

/-- For every context whose subqueries do not depend on the outer row, index, row and expression that
does not read the column at the index: the expression with its positions changed has the same value
({name}`Expr.eval`) over the row without the cell at the index as the expression has over the row. Proof
sketch: {name}`Expr.evaluate_dropColumn`. -/
theorem Expr.eval_dropColumn (context : EvalContext) (rowFree : context.RowFree) (index : Nat)
    (row : List Value) {expression : Expr} (free : expression.readsColumn index = false) :
    (expression.dropColumn index).eval context (row.eraseIdx index) = expression.eval context row := by
  unfold Expr.eval
  rw [(Expr.evaluate_dropColumn context rowFree index row expression free).1]

end Resolved

end Belay.Sqlite.Model
