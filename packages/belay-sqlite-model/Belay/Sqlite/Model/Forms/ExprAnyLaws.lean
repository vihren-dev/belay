module

public import Belay.Sqlite.Model.Forms.ExprAny
import all Belay.Sqlite.Model.Forms.ExprAny

public import Belay.Sqlite.Model.Forms.ExpressionTests
import all Belay.Sqlite.Model.Forms.ExpressionTests

public import Belay.Sqlite.Model.Forms.ClockReads
import all Belay.Sqlite.Model.Forms.ClockReads
public import Belay.Sqlite.Model.Forms.StatementCounterReads
import all Belay.Sqlite.Model.Forms.StatementCounterReads

public section

set_option doc.verso true

/-! Congruence proofs can inspect one level of a traversal while keeping its recursion private. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every node, exactly EXISTS, IN with a query and scalar subqueries name
another query. Proof sketch: inspect the outer constructor. -/
theorem Expr.namesSubquery_step (node : Expr) :
    node.namesSubquery = match node with
    | .exists _ | .inQuery .. | .subquery _ => true
    | .column _ | .literal _ | .now _ | .compare .. | .and .. | .or .. | .not _
    | .isNull .. | .arithmetic .. | .cast .. | .coalesce .. | .json .. | .scalar ..
    | .date .. | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false := by cases node <;> rfl

/-- For every test and expression, traversal checks the root and its immediate subtrees.
Proof sketch: each constructor gives the corresponding traversal equation. -/
theorem Expr.any_step (test : Expr → Bool) (node : Expr) :
    node.any test = match node with
  | expression@(.column _) | expression@(.literal _) | expression@(.now _) | expression@(.exists ..)
  | expression@(.aggregateValue _) | expression@(.parameter _) | expression@(.counter _)
  | expression@(.subquery _) => test expression
  | expression@(.compare _ _ left right _) | expression@(.and left right) | expression@(.or left right)
  | expression@(.arithmetic _ left right) | expression@(.coalesce left right) =>
    test expression || left.any test || right.any test
  | expression@(.not operand) | expression@(.isNull operand _) | expression@(.cast _ operand)
  | expression@(.inQuery operand ..) =>
    test expression || operand.any test
  | expression@(.json _ arguments) | expression@(.date _ arguments) | expression@(.scalar _ arguments) =>
    test expression || arguments.any test
  | expression@(.inList operand values ..) => test expression || operand.any test || values.any test
    := by cases node <;> rfl

/-- For every test, traversal of arguments checks each expression in turn.
Proof sketch: split the argument list into its empty and nonempty cases. -/
theorem Arguments.any_step (test : Expr → Bool) (args : Arguments) :
    args.any test = match args with
  | .nil => false
  | .cons head tail => head.any test || tail.any test
    := by cases args <;> rfl

/-- For every width and expression node, a column read returns true exactly when its position
is at or above the width. Every other node returns false.
Proof sketch: inspect the expression constructor. Only a column has a position. -/
theorem Expr.isColumnFrom_step (width : Nat) (node : Expr) :
    Expr.isColumnFrom width node = match node with
    | .column read => decide (read ≥ width)
    | _ => false := by cases node <;> rfl

/-- A nonempty argument list tests its head and then its tail.
Proof sketch: specialize traversal to the nonempty constructor. -/
theorem Arguments.any_cons (test : Expr → Bool) (head : Expr) (tail : Arguments) :
    (Arguments.cons head tail).any test = (head.any test || tail.any test) := by rfl

/-- An empty argument list has no matching expression.
Proof sketch: specialize traversal to the empty constructor. -/
theorem Arguments.any_nil (test : Expr → Bool) : Arguments.nil.any test = false := by rfl

/-- A fallible call is a JSON call or a scalar function that can fail.
Proof sketch: inspect the constructor at the root of the expression. -/
theorem Expr.isFallibleCall_step (node : Expr) :
    node.isFallibleCall = match node with
    | .json .. => true
    | .scalar function _ => function.canFail
    | _ => false := by cases node <;> rfl

/-- For every width and expression, {name}`Expr.readsBelow` equals the negation of the
search for a column at or above the width. Proof sketch: unfold the test. -/
theorem Expr.readsBelow_eq (width : Nat) (e : Expr) :
    e.readsBelow width = !e.any (Expr.isColumnFrom width) := by rfl

/-- For every expression node the clock test recognizes the current time and date calls
that read the current time. Other nodes do not read the clock themselves.
Proof sketch: inspect the outer constructor. -/
theorem Expr.readsClockHere_step (node : Expr) :
    node.readsClockHere = match node with
    | .now _ => true
    | .date f args => f.readsNow args
    | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
    | .cast .. | .coalesce .. | .json .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList .. | .aggregateValue _
    | .parameter _ | .counter _ => false := by cases node <;> rfl

/-- For every counter kind and expression node, the direct read test is true exactly
for a counter node of that kind and false for every other node.
Proof sketch: inspect the outer constructor. -/
theorem Expr.readsCounterHere_step (kind : CounterKind) (node : Expr) :
    node.readsCounterHere kind = match node with
    | .counter other => decide (other = kind)
    | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic .. | .cast ..
    | .coalesce .. | .json .. | .now _ | .date .. | .scalar .. | .exists .. | .inQuery .. | .subquery _ | .inList ..
    | .aggregateValue _ | .parameter _ => false := by cases node <;> rfl

/-- A direct read of any given counter comes from a counter node.
Proof sketch: only the counter constructor passes the direct read test. -/
theorem Expr.isCounter_of_readsCounterHere (kind : CounterKind) (node : Expr)
    (read : node.readsCounterHere kind = true) : node.isCounter = true := by
  cases node <;> simp_all [Expr.readsCounterHere, Expr.isCounter]

/-- For every expression and position, {name}`Expr.readsColumn` searches the nodes
for a column at that position. Proof sketch: unfold the search. -/
theorem Expr.readsColumn_eq (position : Nat) (e : Expr) :
    e.readsColumn position = e.any (Expr.isColumn position) := by rfl

/-- At each position, {name}`Expr.isColumn` compares the position of a column node
with that position and returns false for every other node. Proof sketch: inspect the node. -/
theorem Expr.isColumn_step (position : Nat) (node : Expr) :
    Expr.isColumn position node = match node with
    | .column read => read == position
    | _ => false := by cases node <;> rfl

/-- A clock read comes from a node that observes the clock.
Proof sketch: unfold the expression traversal. -/
theorem Expr.readsClock_eq (expression : Expr) :
    expression.readsClock = expression.any Expr.readsClockHere := by rfl

/-- A column reference has no fallible call. Proof sketch: compute the leaf check. -/
theorem Expr.column_not_fallible (column : Nat) :
    (Expr.column column).any Expr.isFallibleCall = false := by rfl

end Belay.Sqlite.Model.Resolved
