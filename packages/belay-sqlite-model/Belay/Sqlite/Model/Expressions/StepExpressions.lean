module

public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Values.DateTime.StepClock

public section

set_option doc.verso true

/-! Resolve time-dependent nodes in a projected expression. Keep ordinary
SQL evaluation for arithmetic, affinity, collations, JSON and fault handling.
The producer schedules the rows and the sites eligible for once evaluation. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Core.Effects

/-- Inputs of a single projection. The producer assigns a stable path to
each expression site and identifies the cached expressions in its plan. -/
structure TimedRow where
  /-- Ordinary evaluation inputs, including parameters and subquery results. -/
  context : EvalContext
  /-- This row in production order. -/
  cells : List Value
  /-- Evaluated only on a clock cache miss. -/
  source : StepClock.Source
  /-- Whether the resolved site has a once instruction. -/
  cached : List Nat → Expr → Bool

/-- A demanded reading can be missing. A fault during a demanded
argument prevents replacing that subexpression by a literal. -/
inductive DemandFailure where
  /-- No time supplied for this native step. -/
  | missing (id : RequestId)
  /-- Preserve the fault for the caller's production decision. -/
  | fault (value : Fault)

namespace TimedRow

/-- A single projection shares its step and expression cache with later projections. -/
abbrev Eval := StateT (StepClock Value) (Except DemandFailure)

/-- Read a time-dependent value on demand, reusing a saved result at
a cached site. The saved value can differ from this step's reading. -/
def timed (r : TimedRow) (site : List Nat) (expr : Expr)
    (read : StepClock Value → Except RequestId (Value × StepClock Value)) : Eval Expr :=
  fun s => match (if r.cached site expr then s.once site read else read s) with
    | .error id => .error (.missing id)
    | .ok (v, t) => .ok (.literal v, t)

/-- Evaluate the selector of a lazy expression before deciding which
other operand to visit. Do not demand time after an argument fault. -/
def selector (r : TimedRow) (e : Expr) : Eval Value := do
  let (value, fault) := e.evaluate r.context r.cells
  if fault != .none then throw (.fault fault)
  return value

/-- SQLite tags nonnegative integer literals up to 2147483647 at parse
time. Propagate a known truth value through conjunctions and disjunctions
before visiting either operand. For instance, a real zero or a bound zero
does not receive the integer literal tag. -/
private def folded : Expr → Option Bool
  | .literal (.integer i) => if 0 ≤ i && i ≤ 2147483647 then some (i != 0) else none
  | .and x y =>
    match folded x, folded y with
    | some false, _ | _, some false => some false
    | some true, b | b, some true => b
    | none, none => none
  | .or x y =>
    match folded x, folded y with
    | some true, _ | _, some true => some true
    | some false, b | b, some false => b
    | none, none => none
  | .literal _ | .column _ | .aggregateValue _ | .parameter _ | .counter _ | .exists _
  | .subquery _ | .now _ | .date .. | .compare .. | .arithmetic .. | .not _ | .isNull ..
  | .cast .. | .coalesce .. | .json .. | .scalar .. | .inQuery .. | .inList .. => none

mutual

/-- Resolve clock calls in a projection, skipping unselected COALESCE
and IIF operands. AND and OR in a projection evaluate both operands.
Fold tagged integer literals first. The producer must
supply subqueries with their own schedules. Do not use this traversal
for branch instructions or to infer evaluation order around a fault. -/
def resolve (r : TimedRow) (site : List Nat) (expr : Expr) : Eval Expr := do
  if !expr.readsClock then return expr
  match expr with
  | .literal _ | .column _ | .aggregateValue _ | .parameter _ | .counter _
  | .exists _ | .subquery _ => return expr
  | .now k => r.timed site expr fun s => do
    let (ms, t) ← s.demand r.source
    return (k.value ms, t)
  | .date f args =>
    if r.cached site expr then
      if let some value := (← get).lookup site then return .literal value
    let args ← r.arguments site args
    let (values, fault) := args.evaluate r.context r.cells
    if fault != .none then throw (.fault fault)
    r.timed site expr (fun s => s.date r.source f values)
  | .compare op aff a b c =>
    return .compare op aff (← r.resolve (0 :: site) a) (← r.resolve (1 :: site) b) c
  | .and a b =>
    if folded expr == some false then return .literal (.integer 0)
    return .and (← r.resolve (0 :: site) a) (← r.resolve (1 :: site) b)
  | .or a b =>
    if folded expr == some true then return .literal (.integer 1)
    return .or (← r.resolve (0 :: site) a) (← r.resolve (1 :: site) b)
  | .arithmetic op a b =>
    return .arithmetic op (← r.resolve (0 :: site) a) (← r.resolve (1 :: site) b)
  | .not a => return .not (← r.resolve (0 :: site) a)
  | .isNull a neg => return .isNull (← r.resolve (0 :: site) a) neg
  | .cast aff a => return .cast aff (← r.resolve (0 :: site) a)
  | .coalesce a b =>
    let x ← r.resolve (0 :: site) a
    if !(← r.selector x).isNull then return .coalesce x (.literal .null)
    return .coalesce x (← r.resolve (1 :: site) b)
  | .json f args => return .json f (← r.arguments site args)
  | .scalar f args =>
    if f == .iif then
      let chosen ← r.branch site args
      return .scalar .iif (.cons (.literal (.integer 1)) (.cons chosen .nil))
    return .scalar f (← r.arguments site args)
  | .inQuery a n aff coll neg =>
    return .inQuery (← r.resolve (0 :: site) a) n aff coll neg
  | .inList a args aff coll neg =>
    return .inList (← r.resolve (0 :: site) a) (← r.arguments (1 :: site) args) aff coll neg

/-- Traverse call arguments in their written order. -/
def arguments (r : TimedRow) (site : List Nat) : Arguments → Eval Arguments
  | .nil => pure .nil
  | .cons x xs => do
    return .cons (← r.resolve (0 :: site) x) (← r.arguments (1 :: site) xs)

/-- Visit only the selected branch of a variadic conditional. -/
def branch (r : TimedRow) (site : List Nat) : Arguments → Eval Expr
  | .nil => pure (.literal .null)
  | .cons fallback .nil => r.resolve (0 :: site) fallback
  | .cons cond (.cons x xs) => do
    let test ← r.resolve (0 :: site) cond
    if truthy (← r.selector test) then r.resolve (0 :: 1 :: site) x
    else r.branch (1 :: 1 :: site) xs

end

/-- Evaluate one projection using ordinary SQL operators after resolving
its demanded time inputs. The caller retains the returned step state. -/
def project (r : TimedRow) (site : List Nat) (expr : Expr) : Eval (Value × Fault) := do
  let resolved ← r.resolve site expr
  return resolved.evaluate r.context r.cells

end TimedRow
end Belay.Sqlite.Model.Resolved
