module

public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Expressions.Operations
public import Belay.Sqlite.Model.Forms.Exec
public import Belay.Sqlite.Model.Values.Exec
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.Operations

public section

set_option doc.verso true

/-! These laws relate SQL truth values to the Boolean test used by WHERE. -/



namespace Belay.Sqlite.Model

/-- For every Boolean, SQLite reads the value 1 or 0 ({name}`truth`) as true exactly when the
Boolean is true. Proof sketch: each Boolean gives the integer 1 or 0, and the definitions
compute. -/
@[simp] theorem truthy_truth (holds : Bool) : Resolved.truthy (truth holds) = holds := by
  cases holds <;> rfl

/-- For every Boolean, the value 1 or 0 ({name}`truth`) is not NULL. Proof sketch: each Boolean
gives an integer, and the definitions compute. -/
@[simp] theorem isNull_truth (holds : Bool) : (truth holds).isNull = false := by
  cases holds <;> rfl

/-- NULL is NULL. Proof sketch: the definition computes. -/
@[simp] theorem Value.isNull_null : Value.null.isNull = true := rfl

/-- For every integer, the integer value is not NULL. Proof sketch: the definition computes. -/
theorem Value.isNull_integer (number : Int) : (Value.integer number).isNull = false := rfl

/-- For every real, the real value is not NULL. Proof sketch: the definition computes. -/
theorem Value.isNull_real (bits : UInt64) : (Value.real bits).isNull = false := rfl

/-- For every text, the text value is not NULL. Proof sketch: the definition computes. -/
theorem Value.isNull_text (bytes : List UInt8) : (Value.text bytes).isNull = false := rfl

/-- For every blob, the blob value is not NULL. Proof sketch: the definition computes. -/
theorem Value.isNull_blob (bytes : List UInt8) : (Value.blob bytes).isNull = false := rfl

/-- For every value, {name}`Value.isNull` is true exactly when the value is NULL. Proof sketch: case
analysis on the value; the definition computes in each case. -/
theorem Value.isNull_iff (value : Value) : value.isNull = true ↔ value = .null := by
  cases value <;> simp [Value.isNull]

/-- For every value, {name}`Value.isNull` is false exactly when the value is not NULL. Proof sketch:
case analysis on the value; the definition computes in each case. -/
theorem Value.isNull_eq_false_iff (value : Value) : value.isNull = false ↔ value ≠ .null := by
  cases value <;> simp [Value.isNull]

/-- For every value: if it is NULL, SQLite does not read it as true. Proof sketch: case analysis
on the value; only NULL is NULL, and {name}`Resolved.truthy` gives false for it. -/
theorem Value.truthy_of_isNull {value : Value} (null : value.isNull = true) : Resolved.truthy value = false := by
  cases value <;> simp_all [Value.isNull, Resolved.truthy]

/-- For every value, its truth is {lean}`Truth.true` exactly when SQLite reads it as true
({name}`Resolved.truthy`), which is when a {lit}`WHERE` keeps its row. Proof sketch: split on whether the value is NULL
and, if not, on whether SQLite reads it as true; a NULL value is not true
({name}`Value.truthy_of_isNull`). -/
theorem Value.truth_eq_true (value : Value) : value.truth = .true ↔ Resolved.truthy value = true := by
  cases null : value.isNull
  · cases t : Resolved.truthy value <;> simp [Value.truth, null, t]
  · simp [Value.truth, null, Value.truthy_of_isNull null]

/-- For all values {lit}`a` and {lit}`b`, the truth of {lit}`a AND b` ({name}`Value.and`) is the
three-valued AND ({name}`Truth.and`) of their truths. Proof sketch: split on whether each value is
NULL and whether SQLite reads it as true; a NULL value is not true
({name}`Value.truthy_of_isNull`), and the values 1 and 0 are not NULL and are true and false
({name}`isNull_truth`, {name}`truthy_truth`), so each case simplifies to equal sides. -/
theorem Value.truth_and (a b : Value) : (a.and b).truth = a.truth.and b.truth := by
  cases na : a.isNull <;> cases nb : b.isNull <;>
    (try have := Value.truthy_of_isNull na) <;> (try have := Value.truthy_of_isNull nb) <;>
    cases ta : Resolved.truthy a <;> cases tb : Resolved.truthy b <;>
    simp_all [Value.and, Value.truth, Truth.and, Resolved.falsy]

/-- For all values {lit}`a` and {lit}`b`, the truth of {lit}`a OR b` ({name}`Value.or`) is the
three-valued OR ({name}`Truth.or`) of their truths. Proof sketch: the case split of
{name}`Value.truth_and`. -/
theorem Value.truth_or (a b : Value) : (a.or b).truth = a.truth.or b.truth := by
  cases na : a.isNull <;> cases nb : b.isNull <;>
    (try have := Value.truthy_of_isNull na) <;> (try have := Value.truthy_of_isNull nb) <;>
    cases ta : Resolved.truthy a <;> cases tb : Resolved.truthy b <;>
    simp_all [Value.or, Value.truth, Truth.or]

/-- For every value, the truth of {lit}`NOT a` ({name}`Value.not`) is the three-valued NOT
({name}`Truth.not`) of its truth. Proof sketch: split on whether the value is NULL and whether
SQLite reads it as true; each case simplifies to equal sides. -/
theorem Value.truth_not (value : Value) : value.not.truth = value.truth.not := by
  cases null : value.isNull
  · cases t : Resolved.truthy value <;> simp [Value.not, Value.truth, Truth.not, null, t]
  · simp [Value.not, Value.truth, Truth.not, null]

end Belay.Sqlite.Model

/-! The evaluation laws of the resolved expressions that a query condition uses (ADR 0017, S4):
a column, a literal, a parameter, a comparison with its affinity and collation, {lit}`AND`,
{lit}`OR`, {lit}`NOT` and {lit}`IS NULL`, and the subquery expressions. The value laws
give the value of the expression on a row ({name}`Belay.Sqlite.Model.Resolved.Expr.eval`); the truth
laws give the Boolean that a {lit}`WHERE` takes ({name}`Belay.Sqlite.Model.Resolved.truthy`) in
the Booleans of the parts. -/

namespace Belay.Sqlite.Model.Resolved

/-- The value of a column on a row is the cell at its position, or NULL past the end of the
row. Proof sketch: the definition computes. -/
theorem Expr.eval_column (context : EvalContext) (row : List Value) (position : Nat) :
    (Expr.column position).eval context row = row.getD position .null := by rfl

/-- For every context, row and expression, {name}`Expr.mayFailOn` holds exactly
when evaluation reports a possible or definite fault. Proof sketch: unfold the test. -/
theorem Expr.mayFailOn_eq (context : EvalContext) (row : List Value) (expression : Expr) :
    expression.mayFailOn context row = ((expression.evaluate context row).2 != .none) := by rfl

/-- For every context, row and expression, {name}`Expr.mustFailOn` tests whether
evaluation reports a definite fault. Proof sketch: unfold the test. -/
theorem Expr.mustFailOn_eq (context : EvalContext) (row : List Value) (expression : Expr) :
    expression.mustFailOn context row = ((expression.evaluate context row).2 == .must) := by rfl

/-- For every context, row and literal value, evaluating the literal has no fault.
Proof sketch: literal evaluation returns the value directly. -/
theorem Expr.literal_fault (context : EvalContext) (row : List Value) (value : Value) :
    ((Expr.literal value).evaluate context row).2 = .none := by rfl

/-- The value of a literal is the literal. Proof sketch: the definition computes. -/
theorem Expr.eval_literal (context : EvalContext) (row : List Value) (value : Value) :
    (Expr.literal value).eval context row = value := by rfl

/-- The value of parameter {lit}`number` is the item of the values of the context at that
number, or NULL when there is none ({name}`parameterValue`). Proof sketch: the definition
computes. -/
theorem Expr.eval_parameter (context : EvalContext) (row : List Value) (number : Nat) :
    (Expr.parameter number).eval context row = parameterValue context.parameters number := by rfl

/-- The value of a comparison is the comparison of the operands after the affinity converted them
({name}`comparisonOperands`), under the collation of the comparison. Proof sketch: the definition
computes; the faults of the parts do not change the value. -/
theorem Expr.eval_compare (context : EvalContext) (row : List Value) (operator : Comparison)
    (affinity : Option Affinity) (left right : Expr) (collation : Collation) :
    (Expr.compare operator affinity left right collation).eval context row =
      operator.apply (comparisonOperands affinity (left.eval context row) (right.eval context row)).1
        (comparisonOperands affinity (left.eval context row) (right.eval context row)).2 collation := by rfl

/-- The value of {lit}`AND` is SQLite's {lit}`AND` of the values of the operands
({name}`Value.and`). Proof sketch: the definition computes. -/
theorem Expr.eval_and (context : EvalContext) (row : List Value) (left right : Expr) :
    (Expr.and left right).eval context row = (left.eval context row).and (right.eval context row) := by rfl

/-- The value of {lit}`OR` is SQLite's {lit}`OR` of the values of the operands
({name}`Value.or`). Proof sketch: the definition computes. -/
theorem Expr.eval_or (context : EvalContext) (row : List Value) (left right : Expr) :
    (Expr.or left right).eval context row = (left.eval context row).or (right.eval context row) := by rfl

/-- The value of {lit}`NOT` is SQLite's {lit}`NOT` of the value of the operand
({name}`Value.not`). Proof sketch: the definition computes. -/
theorem Expr.eval_not (context : EvalContext) (row : List Value) (operand : Expr) :
    (Expr.not operand).eval context row = (operand.eval context row).not := by rfl

/-- The value of {lit}`IS NULL` is 1 when the operand is NULL, else 0, and the reverse for
{lit}`IS NOT NULL`. Proof sketch: the definition computes. -/
theorem Expr.eval_isNull (context : EvalContext) (row : List Value) (operand : Expr) (negated : Bool) :
    (Expr.isNull operand negated).eval context row = truth ((operand.eval context row).isNull != negated) := by rfl

/-- SQLite does not read NULL as true. Proof sketch: the definition computes. -/
@[simp] theorem truthy_null : truthy Value.null = false := by rfl

/-- A value that is the result of {lit}`AND` is true exactly when both values are true. Proof
sketch: split on whether each value is NULL and whether SQLite reads it as true; the values 1
and 0 that {name}`Value.and` gives are not NULL and are true and false. -/
theorem truthy_and (a b : Value) : truthy (a.and b) = (truthy a && truthy b) := by
  cases na : a.isNull <;> cases nb : b.isNull <;>
    (try have := Value.truthy_of_isNull na) <;> (try have := Value.truthy_of_isNull nb) <;>
    cases ta : truthy a <;> cases tb : truthy b <;>
    simp_all [Value.and, falsy]

/-- A value that is the result of {lit}`OR` is true exactly when one of the values is true.
Proof sketch: the definition of {name}`Value.or` tests the truth of the two values first. -/
theorem truthy_or (a b : Value) : truthy (a.or b) = (truthy a || truthy b) := by
  unfold Value.or
  cases ta : truthy a <;> cases tb : truthy b <;> cases na : a.isNull <;> cases nb : b.isNull <;> simp_all

/-- A value that is the result of {lit}`NOT` is true exactly when the value is false, which is
not NULL and not true ({name}`Resolved.falsy`). Proof sketch: split on whether the value is
NULL; a NULL value is not true. -/
theorem truthy_not (value : Value) : truthy value.not = falsy value := by
  cases null : value.isNull <;> simp [Value.not, falsy, null]

/-- The comparison {lit}`left op right` for an operator other than {lit}`IS` and {lit}`IS NOT` is
true exactly when neither operand is NULL and the ordering of the operands under the collation
satisfies the operator. Proof sketch: unfold {name}`Comparison.apply`; the operator is one of
the six ordinary ones, whose value is NULL for a NULL operand and 1 or 0 otherwise. -/
theorem truthy_apply_ordinary (operator : Comparison) (notIs : operator ≠ .is) (notIsNot : operator ≠ .isNot)
    (left right : Value) (collation : Collation) :
    truthy (operator.apply left right collation) =
      (!left.isNull && !right.isNull && operator.holds (collation.compare left right)) := by
  cases hl : left.isNull <;> cases hr : right.isNull <;> cases operator <;> simp_all [Comparison.apply]

/-- The value of {lit}`EXISTS (q)` on a row is 1 when the subquery gives a row for the row, else 0.
Proof sketch: the definition computes. -/
theorem Expr.eval_exists (context : EvalContext) (row : List Value) (index : Nat) :
    (Expr.exists index).eval context row = truth !(context.subqueries index row).rows.isEmpty := by rfl

/-- The fault of {lit}`EXISTS (q)` on a row is the fault of the subquery for the row. Proof
sketch: the definition computes. -/
theorem Expr.fault_exists (context : EvalContext) (row : List Value) (index : Nat) :
    ((Expr.exists index).evaluate context row).2 = (context.subqueries index row).fault := by rfl

/-- The value of a scalar subquery on a row is the first value of its first row for the row, or NULL when
it has none. Proof sketch: the definition computes. -/
theorem Expr.eval_subquery (context : EvalContext) (row : List Value) (index : Nat) :
    (Expr.subquery index).eval context row =
      ((context.subqueries index row).rows.head?.bind List.head?).getD .null := by rfl

/-- The fault of a scalar subquery on a row is the fault of the subquery for the row when the first
value of its first row is certain, else {lean}`Fault.may`. Proof sketch: the definition computes. -/
theorem Expr.fault_subquery (context : EvalContext) (row : List Value) (index : Nat) :
    ((Expr.subquery index).evaluate context row).2 =
      if (context.subqueries index row).firstCertain then (context.subqueries index row).fault else .may := by rfl

/-- The value of {lit}`x [NOT] IN (q)` on a row is the value of the membership test
({name}`inValue`) of the operand among the first values of the rows of the subquery for the row. Proof sketch: the
definition computes. -/
theorem Expr.eval_inQuery (context : EvalContext) (row : List Value) (operand : Expr) (index : Nat)
    (affinity : Option Affinity) (collation : Collation) (negated : Bool) :
    (Expr.inQuery operand index affinity collation negated).eval context row =
      inValue affinity collation negated (operand.eval context row)
        ((context.subqueries index row).rows.filterMap List.head?) := by rfl

/-- The fault of {lit}`x [NOT] IN (q)` on a row is the fault of the operand, joined with the fault of
the subquery for the row when the rows of the subquery are certain, and joined with {lean}`Fault.may` when
they are not. A must-fault of the operand stays a must-fault. Proof sketch: the definition computes. -/
theorem Expr.fault_inQuery (context : EvalContext) (row : List Value) (operand : Expr) (index : Nat)
    (affinity : Option Affinity) (collation : Collation) (negated : Bool) :
    ((Expr.inQuery operand index affinity collation negated).evaluate context row).2 =
      (operand.evaluate context row).2.join
        (if (context.subqueries index row).rowsCertain then (context.subqueries index row).fault else .may) := by rfl

/-- The fault of {lit}`NOT x` on a row is the fault of the operand. Proof sketch: the definition
computes. -/
theorem Expr.fault_not (context : EvalContext) (row : List Value) (operand : Expr) :
    ((Expr.not operand).evaluate context row).2 = (operand.evaluate context row).2 := by rfl

/-- The first component of evaluation is the SQL value. Proof sketch: unfold
the projection used by {name}`Expr.eval`. -/
theorem Expr.evaluate_fst (context : EvalContext) (row : List Value) (expression : Expr) :
    (expression.evaluate context row).1 = expression.eval context row := by rfl

/-- Negating a two-valued SQL test flips its Boolean result. Proof sketch:
check the integer values of the two cases. -/
theorem not_truth (test : Bool) : (truth test).not = truth (!test) := by
  cases test <;> rfl

/-! Values of individual expression nodes and their argument lists. -/


/-- The value of an arithmetic operator is the operator applied to the values of its operands
({name}`ArithmeticOperator.apply`). Proof sketch: the definition computes. -/
theorem Expr.eval_arithmetic (context : EvalContext) (row : List Value) (operator : ArithmeticOperator)
    (left right : Expr) :
    (Expr.arithmetic operator left right).eval context row =
      operator.apply (left.eval context row) (right.eval context row) := by rfl

/-- The value of {lit}`CAST` is the conversion of the operand's value to the affinity
({name}`castValue`). Proof sketch: the definition computes. -/
theorem Expr.eval_cast (context : EvalContext) (row : List Value) (affinity : Affinity) (operand : Expr) :
    (Expr.cast affinity operand).eval context row = castValue affinity (operand.eval context row) := by rfl

/-- The value of {lit}`COALESCE` is the first operand's value when it is not NULL, else the second's.
Proof sketch: the definition computes. -/
theorem Expr.eval_coalesce (context : EvalContext) (row : List Value) (first rest : Expr) :
    (Expr.coalesce first rest).eval context row =
      if (first.eval context row).isNull then rest.eval context row else first.eval context row := by rfl

/-- The value of a JSON function call is the result of the function over the values of its
arguments and their JSON subtypes ({name}`Json.apply`), or NULL when it fails. Proof sketch: the
definition computes. -/
theorem Expr.eval_json (context : EvalContext) (row : List Value) (function : JsonFunction) (arguments : Arguments) :
    (Expr.json function arguments).eval context row =
      match Json.apply function ((arguments.eval context row).zip (arguments.givesJson context row)) with
      | .ok value => value
      | .error _ => .null := by rfl

/-- The value of a date and time function call is its value at the context's clock over the
values of its arguments ({name}`DateFunction.value`). Proof sketch: the definition computes. -/
theorem Expr.eval_date (context : EvalContext) (row : List Value) (function : DateFunction) (arguments : Arguments) :
    (Expr.date function arguments).eval context row = function.value context.clock (arguments.eval context row) := by rfl

/-- The value of an aggregate inside an expression is the context's value of the aggregate, or
NULL when the context has none at the index. Proof sketch: the definition computes. -/
theorem Expr.eval_aggregateValue (context : EvalContext) (row : List Value) (index : Nat) :
    (Expr.aggregateValue index).eval context row = context.aggregates.getD index .null := by rfl

/-- The value of {lit}`x [NOT] IN (values)` is the membership test ({name}`inValue`) of the
operand's value among the values of the list. Proof sketch: the definition computes. -/
theorem Expr.eval_inList (context : EvalContext) (row : List Value) (operand : Expr) (values : Arguments)
    (affinity : Option Affinity) (collation : Collation) (negated : Bool) :
    (Expr.inList operand values affinity collation negated).eval context row =
      inValue affinity collation negated (operand.eval context row) (values.eval context row) := by rfl

/-- The values of no arguments are no values. Proof sketch: the definition computes. -/
theorem Arguments.eval_nil (context : EvalContext) (row : List Value) : Arguments.nil.eval context row = [] := by rfl

/-- The values of arguments are the value of the first argument, then the values of the rest, in written
order. Proof sketch: the definition computes. -/
theorem Arguments.eval_cons (context : EvalContext) (row : List Value) (head : Expr) (tail : Arguments) :
    (Arguments.cons head tail).eval context row = head.eval context row :: tail.eval context row := by rfl

/-- The value of {lit}`iif` with its arguments is {name}`iifValue` of their values, and NULL
without arguments. Proof sketch: cases on the arguments; the definition computes. -/
theorem Expr.eval_iif (context : EvalContext) (row : List Value) (arguments : Arguments) :
    (Expr.scalar .iif arguments).eval context row =
      match arguments with
      | .nil => .null
      | .cons _ _ => iifValue (arguments.eval context row) := by
  cases arguments <;> rfl

/-- The value of a call of a scalar function other than {lit}`iif` is the function applied to
the values of its arguments ({name}`ScalarFunction.apply`), or NULL when it fails. Proof sketch:
cases on the function; the definition computes for each. -/
theorem Expr.eval_scalar (context : EvalContext) (row : List Value) {function : ScalarFunction}
    (notIif : function ≠ .iif) (arguments : Arguments) :
    (Expr.scalar function arguments).eval context row =
      match function.apply (arguments.eval context row) with
      | .ok value => value
      | .error _ => .null := by
  cases function <;> first | exact absurd rfl notIif | rfl

/-- {lit}`IS NULL` is true on a row exactly when its operand is NULL there, and {lit}`IS NOT NULL`
exactly when it is not. Proof sketch: the value is {name}`truth` of the test. -/
theorem truthy_isNull (context : EvalContext) (row : List Value) (operand : Expr) (negated : Bool) :
    truthy ((Expr.isNull operand negated).eval context row) = ((operand.eval context row).isNull != negated) := by
  rw [Expr.eval_isNull, truthy_truth]

/-- The value of a time keyword is its text at the context's clock ({name}`TimeKeyword.value`).
Proof sketch: the definition computes. -/
theorem Expr.eval_now (context : EvalContext) (row : List Value) (keyword : TimeKeyword) :
    (Expr.now keyword).eval context row = keyword.value context.clock := by rfl

/-- The value of a counter call is the context's counter of the kind as an integer, or NULL when
the counter is unknown. Proof sketch: the definition computes. -/
theorem Expr.eval_counter (context : EvalContext) (row : List Value) (kind : CounterKind) :
    (Expr.counter kind).eval context row = ((context.counters.read kind).map Value.integer).getD .null := by rfl

/-! The plain evaluation context supplies a quiet subquery callback. -/


/-- Every plain context is quiet. Its empty run has no fault by definition. -/
theorem EvalContext.plain_quiet (clock : Int) : (EvalContext.plain clock).Quiet :=
  fun _ _ => rfl

/-- For every clock, {name}`EvalContext.plain` starts with no aggregate slots.
Proof sketch: the constructor uses the empty default. -/
theorem EvalContext.plain_aggregates (clock : Int) :
    (EvalContext.plain clock).aggregates = [] := by rfl

/-- At every clock, index and outer row, the plain context supplies a faultless empty run.
Proof sketch: apply its constant callback. -/
theorem EvalContext.plain_subqueries (clock : Int) (index : Nat) (row : List Value) :
    (EvalContext.plain clock).subqueries index row = { rows := [], fault := .none } := by rfl

/-- A NOT EXISTS expression evaluates to 1 without a fault when its subquery has no rows and no
fault. Proof sketch: evaluate EXISTS from the empty rows, then negate its value. -/
theorem Expr.evaluate_not_exists_empty (context : EvalContext) (row : List Value) (index : Nat)
    (rows : (context.subqueries index row).rows = [])
    (fault : (context.subqueries index row).fault = .none) :
    (Expr.not (.exists index)).evaluate context row = (.integer 1, .none) := by
  apply Prod.ext
  · rw [Expr.evaluate_fst, Expr.eval_not, Expr.eval_exists, rows]
    rw [not_truth]; rfl
  · rw [Expr.fault_not, Expr.fault_exists, fault]

/-- A context is certain exactly when every index and outer row give both a certain first
result and certain rows. Proof sketch: unfold the two requirements. -/
theorem EvalContext.certain_iff (ctx : EvalContext) :
    ctx.Certain ↔ ∀ index row, (ctx.subqueries index row).firstCertain = true ∧
      (ctx.subqueries index row).rowsCertain = true := by rfl

/-- For every fault, joining it after a faultless computation leaves it unchanged.
Proof sketch: the first clause of {name}`Fault.join` returns the second argument. -/
theorem Fault.none_join (other : Fault) : Fault.none.join other = other := by rfl

/-- Joining a possible fault to any fault other than a certain failure cannot
produce a certain failure. Proof sketch: inspect the three possible input faults. -/
theorem Fault.join_may_ne_must {fault : Fault} (clean : fault ≠ .must) :
    fault.join .may ≠ .must := by
  cases fault <;> simp_all [Fault.join]

/-- A plain context starts with the supplied clock and empty subquery results.
Proof sketch: expand the plain context and its default fields. -/
theorem EvalContext.plain_eq (clock : Int) :
    EvalContext.plain clock = { clock, subqueries := fun _ _ => { rows := [], fault := .none } } := by rfl

/-- Softening a faultless result leaves it faultless. Proof sketch: use the
faultless case of {name}`Fault.soften`. -/
theorem Fault.soften_none : Fault.none.soften = .none := by rfl

/-- The integer one passes a WHERE filter. Proof sketch: compute its truth value. -/
theorem truthy_one : truthy (.integer 1) = true := by rfl

/-! The fault rules of the resolved expressions (ADR 0027 D1, expression phase) describe the
fault of each of the 21 expression constructors in terms of the faults of its parts. A column, a
literal, a parameter, a time keyword, a counter call and an aggregate value have no fault; a
comparison, arithmetic and {lit}`IN` of a list join the faults of their parts
({name}`Belay.Sqlite.Model.Resolved.Fault.join`), and {lit}`AND`, {lit}`OR`, {lit}`COALESCE`
soften them ({name}`Belay.Sqlite.Model.Resolved.Fault.soften`), because SQLite may skip an
operand; a function call adds the fault of its result. A value rule does not discharge the fault
obligation: the execution rule needs both. -/


/-- A column has no fault. Proof sketch: the definition computes. -/
theorem Expr.fault_column (context : EvalContext) (row : List Value) (position : Nat) :
    ((Expr.column position).evaluate context row).2 = .none := by rfl

/-- A literal has no fault. Proof sketch: the definition computes. -/
theorem Expr.fault_literal (context : EvalContext) (row : List Value) (value : Value) :
    ((Expr.literal value).evaluate context row).2 = .none := by rfl

/-- A parameter has no fault. Proof sketch: the definition computes. -/
theorem Expr.fault_parameter (context : EvalContext) (row : List Value) (number : Nat) :
    ((Expr.parameter number).evaluate context row).2 = .none := by rfl

/-- A time keyword has no fault. Proof sketch: the definition computes. -/
theorem Expr.fault_now (context : EvalContext) (row : List Value) (keyword : TimeKeyword) :
    ((Expr.now keyword).evaluate context row).2 = .none := by rfl

/-- A counter call has no fault. Proof sketch: the definition computes. -/
theorem Expr.fault_counter (context : EvalContext) (row : List Value) (kind : CounterKind) :
    ((Expr.counter kind).evaluate context row).2 = .none := by rfl

/-- An aggregate value has no fault. Proof sketch: the definition computes. -/
theorem Expr.fault_aggregateValue (context : EvalContext) (row : List Value) (index : Nat) :
    ((Expr.aggregateValue index).evaluate context row).2 = .none := by rfl

/-- The fault of a comparison is the join of the faults of its operands. Proof sketch: the
definition computes. -/
theorem Expr.fault_compare (context : EvalContext) (row : List Value) (operator : Comparison)
    (affinity : Option Affinity) (left right : Expr) (collation : Collation) :
    ((Expr.compare operator affinity left right collation).evaluate context row).2 =
      (left.evaluate context row).2.join (right.evaluate context row).2 := by rfl

/-- The fault of {lit}`AND` is the softened join of the faults of its operands. Proof sketch: the
definition computes. -/
theorem Expr.fault_and (context : EvalContext) (row : List Value) (left right : Expr) :
    ((Expr.and left right).evaluate context row).2 =
      ((left.evaluate context row).2.join (right.evaluate context row).2).soften := by rfl

/-- The fault of {lit}`OR` is the softened join of the faults of its operands. Proof sketch: the
definition computes. -/
theorem Expr.fault_or (context : EvalContext) (row : List Value) (left right : Expr) :
    ((Expr.or left right).evaluate context row).2 =
      ((left.evaluate context row).2.join (right.evaluate context row).2).soften := by rfl

/-- The fault of {lit}`IS NULL` is the fault of its operand. Proof sketch: the definition
computes. -/
theorem Expr.fault_isNull (context : EvalContext) (row : List Value) (operand : Expr) (negated : Bool) :
    ((Expr.isNull operand negated).evaluate context row).2 = (operand.evaluate context row).2 := by rfl

/-- The fault of an arithmetic operator is the join of the faults of its operands. Proof sketch:
the definition computes. -/
theorem Expr.fault_arithmetic (context : EvalContext) (row : List Value) (operator : ArithmeticOperator)
    (left right : Expr) :
    ((Expr.arithmetic operator left right).evaluate context row).2 =
      (left.evaluate context row).2.join (right.evaluate context row).2 := by rfl

/-- The fault of {lit}`CAST` is the fault of its operand. Proof sketch: the definition computes. -/
theorem Expr.fault_cast (context : EvalContext) (row : List Value) (affinity : Affinity) (operand : Expr) :
    ((Expr.cast affinity operand).evaluate context row).2 = (operand.evaluate context row).2 := by rfl

/-- The fault of {lit}`COALESCE` is the softened join of the faults of its operands. Proof sketch:
the definition computes. -/
theorem Expr.fault_coalesce (context : EvalContext) (row : List Value) (first rest : Expr) :
    ((Expr.coalesce first rest).evaluate context row).2 =
      ((first.evaluate context row).2.join (rest.evaluate context row).2).soften := by rfl

/-- The fault of a JSON function call is the fault of its arguments joined with the fault of
its result ({name}`Fault.ofJson`). Proof sketch: the definition computes. -/
theorem Expr.fault_json (context : EvalContext) (row : List Value) (function : JsonFunction) (arguments : Arguments) :
    ((Expr.json function arguments).evaluate context row).2 =
      (arguments.evaluate context row).2.join
        (Fault.ofJson (Json.apply function ((arguments.eval context row).zip (arguments.givesJson context row)))) := by rfl

/-- The fault of a date and time function call is the fault of its arguments. Proof sketch: the
definition computes. -/
theorem Expr.fault_date (context : EvalContext) (row : List Value) (function : DateFunction) (arguments : Arguments) :
    ((Expr.date function arguments).evaluate context row).2 = (arguments.evaluate context row).2 := by rfl

/-- The fault of {lit}`x [NOT] IN (values)` is the fault of the operand joined with the softened
fault of the values. Proof sketch: the definition computes. -/
theorem Expr.fault_inList (context : EvalContext) (row : List Value) (operand : Expr) (values : Arguments)
    (affinity : Option Affinity) (collation : Collation) (negated : Bool) :
    ((Expr.inList operand values affinity collation negated).evaluate context row).2 =
      (operand.evaluate context row).2.join (values.evaluate context row).2.soften := by rfl

/-- The fault of {lit}`iif` is none without arguments, else the fault of its first argument
joined with the softened fault of the others. Proof sketch: cases on the arguments; the
definition computes. -/
theorem Expr.fault_iif (context : EvalContext) (row : List Value) (arguments : Arguments) :
    ((Expr.scalar .iif arguments).evaluate context row).2 =
      match arguments with
      | .nil => .none
      | .cons condition rest => (condition.evaluate context row).2.join (rest.evaluate context row).2.soften := by
  cases arguments <;> rfl

/-- The fault of a call of a scalar function other than {lit}`iif` is the fault of its arguments
joined with the fault of its result ({name}`Fault.ofFunction`). Proof sketch: cases on the
function; the definition computes for each. -/
theorem Expr.fault_scalar (context : EvalContext) (row : List Value) {function : ScalarFunction}
    (notIif : function ≠ .iif) (arguments : Arguments) :
    ((Expr.scalar function arguments).evaluate context row).2 =
      (arguments.evaluate context row).2.join (Fault.ofFunction (function.apply (arguments.eval context row))) := by
  cases function <;> first | exact absurd rfl notIif | rfl

/-! Classify faults of a query whose outcome is definite. -/

/-- A fault that is not {lit}`may` is not {lit}`must` exactly when it is {lit}`none`: the model
describes a query only when its faults are none or {lit}`must`. Proof sketch: case analysis on the
three faults; the case {lit}`may` is excluded by the hypothesis. -/
theorem Fault.ne_must_iff_none (fault : Fault) (notMay : fault ≠ .may) :
    fault ≠ .must ↔ fault = .none := by
  cases fault <;> simp_all

end Belay.Sqlite.Model.Resolved

