module

public import Belay.Sqlite.Model.Forms.Resolved
public import Belay.Sqlite.Model.Forms.Syntax
import all Belay.Sqlite.Model.Forms.Resolved
import all Belay.Sqlite.Model.Forms.Syntax

public section

set_option doc.verso true

/-! Congruence proofs can inspect one level of a traversal while keeping its recursion private. -/

namespace Belay.Sqlite.Model

namespace Resolved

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

/-! Inspect the result of an aggregate without running the query. -/

/-- Counting rows never selects a particular input row by a minimum or maximum.
Proof sketch: specialize the deciding aggregate to COUNT. -/
theorem Aggregate.minOrMax_countRows : Aggregate.countRows.minOrMax = none := by rfl

/-- An aggregate output inherits the failure flag of its aggregate function.
Proof sketch: expand the output test for an aggregate column. -/
theorem Output.canFail_aggregate (a : Aggregate) : (Output.aggregate a).canFail = a.canFail := by rfl

/-! Laws of the traversal {name}`Belay.Sqlite.Model.Resolved.Expr.any` (ADR 0017, S4): a test that holds
only where a second test holds finds a part only where the second test does. -/


mutual
/-- For two tests of a node where the first implies the second, an expression with a part that the first
finds has a part that the second finds. Proof sketch: by recursion on the expression; the node itself
by the implication, and each part by the recursion. -/
theorem Expr.any_mono (first second : Expr → Bool) (implies : ∀ node, first node = true → second node = true) :
    ∀ expression : Expr, expression.any first = true → expression.any second = true
  | .column _ | .literal _ | .now _ | .exists _ | .aggregateValue _ | .parameter _ | .counter _ | .subquery _ => by
    simpa [Expr.any] using implies _
  | .compare _ _ left right _ => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (fun hit => hit.imp (implies _) (Expr.any_mono first second implies left))
      (Expr.any_mono first second implies right)
  | .and left right => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (fun hit => hit.imp (implies _) (Expr.any_mono first second implies left))
      (Expr.any_mono first second implies right)
  | .or left right => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (fun hit => hit.imp (implies _) (Expr.any_mono first second implies left))
      (Expr.any_mono first second implies right)
  | .arithmetic _ left right => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (fun hit => hit.imp (implies _) (Expr.any_mono first second implies left))
      (Expr.any_mono first second implies right)
  | .coalesce left right => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (fun hit => hit.imp (implies _) (Expr.any_mono first second implies left))
      (Expr.any_mono first second implies right)
  | .not operand => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (implies _) (Expr.any_mono first second implies operand)
  | .isNull operand _ => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (implies _) (Expr.any_mono first second implies operand)
  | .cast _ operand => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (implies _) (Expr.any_mono first second implies operand)
  | .inQuery operand .. => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (implies _) (Expr.any_mono first second implies operand)
  | .json _ arguments => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (implies _) (Arguments.any_mono first second implies arguments)
  | .date _ arguments => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (implies _) (Arguments.any_mono first second implies arguments)
  | .scalar _ arguments => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (implies _) (Arguments.any_mono first second implies arguments)
  | .inList operand values .. => by
    simp only [Expr.any, Bool.or_eq_true]
    exact fun hit => hit.imp (fun hit => hit.imp (implies _) (Expr.any_mono first second implies operand))
      (Arguments.any_mono first second implies values)

/-- For two tests of a node where the first implies the second, arguments with a part that the first
finds have a part that the second finds. Proof sketch: by recursion on the arguments, as for
{name}`Expr.any_mono`. -/
theorem Arguments.any_mono (first second : Expr → Bool) (implies : ∀ node, first node = true → second node = true) :
    ∀ arguments : Arguments, arguments.any first = true → arguments.any second = true
  | .nil => by simp [Arguments.any]
  | .cons head tail => by
    simp only [Arguments.any, Bool.or_eq_true]
    exact fun hit => hit.imp (Expr.any_mono first second implies head) (Arguments.any_mono first second implies tail)
end

/-- For a test and an expression with no part that the test finds, no part satisfies a stronger test that also
requires another condition. Proof sketch: {name}`Expr.any_mono` with the stronger test as the first. -/
theorem Expr.any_and_eq_false (test other : Expr → Bool) (expression : Expr) (none : expression.any test = false) :
    expression.any (fun node => test node && other node) = false := by
  refine Bool.eq_false_iff.mpr fun found => ?_
  have := Expr.any_mono (fun node => test node && other node) test (fun node hit => (Bool.and_eq_true_iff.mp hit).1)
    expression found
  simp_all

/-- The constant-false test finds no expression node. Proof sketch: mutual induction
through the existing traversal; every disjunction has only false inputs. -/
theorem Expr.any_false (expression : Expr) : expression.any (fun _ => false) = false := by
  induction expression using Expr.rec
    (motive_2 := fun arguments => arguments.any (fun _ => false) = false) <;>
    simp_all [Expr.any, Arguments.any]

/-! Characterize a first table source independently of query evaluation. -/


/-- For every position, {name}`QuerySource.first` gives an inner source for the table
at that position with no join condition.
Proof sketch: expand the constructor at the given table position. -/
theorem QuerySource.first_eq (position : Nat) :
    QuerySource.first position = { kind := .inner, source := .table position, condition := none } := by rfl

/-- For every compound, {name}`Compound.terms` lists the first operand followed by each
remaining operand in order. Proof sketch: unfold the projection of the operand indices. -/
theorem Compound.terms_eq (compound : Compound) :
    compound.terms = compound.first :: compound.rest.map (·.2) := by rfl

/-- {name}`Source.isEach` returns {lit}`true` for every {lit}`json_each` source and
{lit}`false` for every other source. Proof sketch: inspect each source constructor. -/
theorem Source.isEach_eq (source : Source) :
    source.isEach = match source with
      | .each .. => true
      | .table _ | .rowidTable _ | .initialTable _ | .subquery .. | .pragma _ => false := by cases source <;> rfl

/-- If a query reads no initial data, none of its joins uses an initial table.
Proof sketch: the test on the source list excludes each such table. -/
theorem Query.no_initial_source {query : Query} (unused : query.readsInitial = false)
    {join : QuerySource} (member : join ∈ query.sources) (position : Nat) :
    join.source ≠ .initialTable position := by
  simp only [Query.readsInitial, List.any_eq_false] at unused
  have absent := unused join member
  intro eq
  simp [eq, Source.isInitial] at absent

/-- For every query with {name}`Query.readsCurrent` false and every join in its sources,
the source differs from both {name}`Source.table` and {name}`Source.rowidTable` at every
position and from {name}`Source.pragma` for every choice of rows.
Proof sketch: any such constructor would make the source test succeed. -/
theorem Query.no_current_source {query : Query} (unused : query.readsCurrent = false)
    {join : QuerySource} (member : join ∈ query.sources) :
    (∀ position, join.source ≠ .table position) ∧ (∀ position, join.source ≠ .rowidTable position) ∧
      (∀ rows, join.source ≠ .pragma rows) := by
  simp only [Query.readsCurrent, List.any_eq_false] at unused
  have absent := unused join member
  refine ⟨?_, ?_, ?_⟩ <;> intro _ eq <;> simp [eq, Source.readsCurrent] at absent

/-- A foreign key check always reports the child, rowid, parent and key number.
Proof sketch: Evaluate the width in the foreign key check case, which ignores the table filter. -/
theorem PragmaRows.width_foreignKeyCheck (table : Option Nat) :
    (PragmaRows.foreignKeyCheck table).width = 4 := by rfl

/-- Literal values never read a column, at any width.
Proof sketch: traversal tests only the literal itself. -/
theorem Expr.readsBelow_literal (width : Nat) (value : Value) :
    (Expr.literal value).readsBelow width = true := by rfl

end Resolved

/-! A pragma that writes a setting cannot belong to a read-only script. -/

namespace Syntax

/-- Supplying a value makes a setting pragma a write.
Proof sketch: the optional value is present, so the read-only test fails. -/
theorem Pragma.readsOnly_setting_some (setting : PragmaSetting) (value : Bool) :
    (Pragma.setting setting (some value)).readsOnly = false := by rfl

/-! The structural comparison of SQL expressions is reflexive. -/

/-- For every expression, it is the same as itself ({name}`Syntax.Expr.same`). Proof sketch:
induction over the expression and its lists; each constructor compares equal parts. -/
theorem Expr.same_self (a : Syntax.Expr) : a.same a = true := by
  induction a using Syntax.Expr.rec (motive_2 := fun xs => Syntax.Expr.sameList xs xs = true)
    (motive_3 := fun x => x.all (fun e => e.same e) = true)
  all_goals first
    | simp_all [Syntax.Expr.same, Syntax.Expr.sameList]
    | (rename_i message _; cases message <;> simp_all [Syntax.Expr.same])

end Syntax

/-! Increasing the width preserves the bound on column reads. -/

open Resolved

/-- For every width, larger width and expression: if the expression reads no column at or after the
width ({name}`Expr.isColumnFrom`, {name}`Expr.any`), it reads none at or after the larger width.
Proof sketch: induction over the mutual expression and argument types; a column below the width is
below the larger width, and every other node combines its parts. -/
theorem Expr.any_isColumnFrom_mono {width other : Nat} (le : width ≤ other) (expression : Expr)
    (below : expression.any (Expr.isColumnFrom width) = false) :
    expression.any (Expr.isColumnFrom other) = false := by
  induction expression using Expr.rec
    (motive_2 := fun arguments => arguments.any (Expr.isColumnFrom width) = false →
      arguments.any (Expr.isColumnFrom other) = false)
  all_goals simp_all [Expr.any, Arguments.any, Expr.isColumnFrom]
  all_goals omega

/-- For every expression that reads only columns below a width and every larger width, the
expression reads only columns below the larger width ({name}`Expr.readsBelow`). Proof sketch:
{name}`Expr.any_isColumnFrom_mono`. -/
theorem Expr.readsBelow_mono {width other : Nat} (le : width ≤ other) {expression : Expr}
    (below : expression.readsBelow width = true) : expression.readsBelow other = true := by
  simp only [Expr.readsBelow, Bool.not_eq_true'] at below ⊢
  exact Expr.any_isColumnFrom_mono le expression below

end Belay.Sqlite.Model
