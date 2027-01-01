module

public import BelaySqliteDomain.Resolution.Scope.Bindings
public import BelaySqliteDomain.Resolution.Scope.Traced
public import BelaySqliteDomain.Resolution.Select.FunctionCalls
public import BelaySqliteDomain.Resolution.Select.Functions
public import BelaySqliteDomain.Resolution.Select.JoinUsing
public import BelaySqliteDomain.Resolution.Select.Operands
public import BelaySqliteDomain.Resolution.Select.SyntaxExpressions
import BelaySqliteDomain.Resolution.Scope.TracedLaws
import BelaySqliteDomain.Resolution.TracedAttr
import Lean.Meta.Tactic.Simp.RegisterCommand -- shake: keep (compile-time simp dependencies)
import all BelaySqliteDomain.Resolution.Scope.Bindings
import all BelaySqliteDomain.Resolution.Scope.Traced
import all BelaySqliteDomain.Resolution.Select.Functions
import all BelaySqliteDomain.Resolution.Select.Operands

public section

set_option doc.verso true

/-! The equations of {lit}`resolveOperand`, {lit}`resolveArguments` and {lit}`resolveCase`, one for each
form of expression, in the shape that the functions had before the name trace was threaded through
them. Each is the projection of the traced arm, so a proof that unfolds the resolver with
{lit}`simp only [traced_arms]` meets the same bodies as before. -/

namespace Belay.Sqlite.Model

variable (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (misuse : Bool)

/-- Finalizing a branch preserves its result. The visit changes only the log. -/
@[traced_drop] private theorem resolveOperandTraced.finish_drop (written : Syntax.Expr) (step : Traced ValueIssue Operand) :
    (resolveOperandTraced.finish scope written step).drop = step.drop := by rfl

/-- For every unqualified name: it is the operand of its name when the scope has one column of it,
and otherwise a model restriction for a rowid name, a text literal for a double-quoted name when
{lit}`dqs` is on, the integer of an unquoted {lit}`TRUE` or {lit}`FALSE`, or SQLite's error. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_arms] theorem resolveOperand_arm_identifier (name : Identifier) (quote : Syntax.QuoteKind) :
    resolveOperand dqs scope shapes misuse (.identifier name quote) = (match scope.resolveName name with
    | .found _ reads => scope.nameRead reads
    | .missing =>
      if rowidName name && scope.any (fun source => source.namesVisible && source.hasRowid) then
        .error (.restriction [] .rowidName)
      else if quote == .double && dqs then .ok (.literal (.text name.bytes), none)
      else if quote == .none && booleanKeywordName name then
        .ok (.literal (.integer (if name.isKeyword (bytes! "true") then 1 else 0)), none)
      else .error (.prepare (.noSuchColumn name))
    | .ambiguous => .error (.prepare (.ambiguousColumn name))) := by
  simp only [resolveOperand, resolveOperandTraced, identifierTraced]
  cases scope.resolveName name <;> simp only [traced_drop, missingUse]
  all_goals repeat' split
  all_goals simp_all [traced_drop]


/-- For every qualified name {lit}`schema.source.column`: it is the operand of its column when the
sources of the qualifier have one, and otherwise a model restriction for a rowid name, or SQLite's
{lit}`ambiguous column name` or {lit}`no such column`, written with the qualifier. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_arms] theorem resolveOperand_arm_qualified (source column : Identifier) (schema : Option Identifier) :
    resolveOperand dqs scope shapes misuse (.qualified source column schema) =
    (match scope.resolveSchemaQualified source column schema with
    | .found _ reads => scope.nameRead reads
    | .missing =>
      if rowidName column && (scope.inSchema schema).rowidSource source then .error (.restriction [] .rowidName)
      else .error (.prepare (.noSuchColumn (qualifiedName schema source column)))
    | .ambiguous => .error (.prepare (.ambiguousColumn (qualifiedName schema source column)))) := by
  simp only [resolveOperand, resolveOperandTraced, qualifiedTraced]
  cases scope.resolveSchemaQualified source column schema <;> simp only [traced_drop]
  all_goals repeat' split
  all_goals simp_all [traced_drop]

/-- For every comparison: both operands resolve, each with its issues under its own child; a truth
test such as {lit}`x IS TRUE` is the test of the left operand, and any other comparison keeps the
affinity of {name}`comparisonAffinity` and the collation of {name}`comparisonCollation`. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_compare (operator : Comparison) (left right : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.compare operator left right) = (do
    let a ← (resolveOperand dqs scope shapes misuse left).mapError (·.under [1])
    let b ← (resolveOperand dqs scope shapes misuse right).mapError (·.under [2])
    if truthTest operator right b.1 then
      -- x IS [NOT] TRUE is (NOT NOT x) IS [NOT] 1, and x IS [NOT] FALSE is (NOT x) IS [NOT] 1.
      let tested := if b.1.literal? == some (.integer 1) then .not (.not a.1) else .not a.1
      .ok (.compare operator none tested (.literal (.integer 1)), none)
    else .ok (.compare operator (comparisonAffinity a.2 b.2) a.1 b.1 (comparisonCollation scope left right), none)) := by
  simp only [resolveOperand, resolveOperandTraced, compareTraced, traced_drop]

/-- For every {lit}`COLLATE`: the operand resolves, and a collation name that is none of the three
collations of SQLite is a model restriction. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_collate (operand : Syntax.Expr) (name : Identifier) :
    resolveOperand dqs scope shapes misuse (.collate operand name) = (do
    let resolved ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
    if (Collation.named? name).isNone then .error (.restriction [] .unknownCollation) else .ok resolved) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every {lit}`AND`: both operands resolve as conditions. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_and (left right : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.and left right) = (do
    let a ← condition [0] (resolveOperand dqs scope shapes misuse left)
    let b ← condition [1] (resolveOperand dqs scope shapes misuse right)
    .ok (.and a b, none)) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every {lit}`OR`: both operands resolve as conditions. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_or (left right : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.or left right) = (do
    let a ← condition [0] (resolveOperand dqs scope shapes misuse left)
    let b ← condition [1] (resolveOperand dqs scope shapes misuse right)
    .ok (.or a b, none)) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every {lit}`NOT`: the operand resolves as a condition. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_not (operand : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.not operand) = (do
    let a ← condition [0] (resolveOperand dqs scope shapes misuse operand)
    .ok (.not a, none)) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every {lit}`IS NULL`: the operand resolves, and the test has no affinity. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_isNull (operand : Syntax.Expr) (negated : Bool) :
    resolveOperand dqs scope shapes misuse (.isNull operand negated) = (do
    let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
    .ok (.isNull a.1 negated, none)) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every arithmetic operator: both operands resolve, and the result has no affinity. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_arithmetic (operator : ArithmeticOperator) (left right : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.arithmetic operator left right) = (do
    let a ← (resolveOperand dqs scope shapes misuse left).mapError (·.under [1])
    let b ← (resolveOperand dqs scope shapes misuse right).mapError (·.under [2])
    .ok (.arithmetic operator a.1 b.1, none)) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every {lit}`CAST`: the operand resolves, and the result has the affinity of the type name. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_cast (operand : Syntax.Expr) (typeName : String) :
    resolveOperand dqs scope shapes misuse (.cast operand typeName) = (do
    let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
    let affinity := affinityOf (some typeName)
    .ok (.cast affinity a.1, some affinity)) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every numeric literal: the value of {name}`queryNumeric` without a sign. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_numeric_literal (text : String) :
    resolveOperand dqs scope shapes misuse (.numeric text) =
    (queryNumeric text false).map fun value => (.literal value, none) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every negated numeric literal: the value of {name}`queryNumeric` with a sign. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_negate_literal (text : String) :
    resolveOperand dqs scope shapes misuse (.negate (.numeric text)) =
    (queryNumeric text true).map fun value => (.literal value, none) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every other unary minus: {lit}`0 - operand`, as SQLite generates it. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_arms] theorem resolveOperand_arm_negate (operand : Syntax.Expr) (notNumeric : ∀ text, operand ≠ .numeric text) :
    resolveOperand dqs scope shapes misuse (.negate operand) = (do
    let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
    .ok (.arithmetic .subtract (.literal (.integer 0)) a.1, none)) := by
  cases operand <;> first | exact absurd rfl (notNumeric _) | simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every unary plus: the operand's value without its affinity. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_positive (operand : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.positive operand) = (do
    let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
    .ok (a.1, none)) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-! Equations for resolving function calls, literals, parameters and subqueries without their traces.
They preserve the case split used by proofs written before the resolver recorded name traces. -/

/-- For every call: the arguments resolve first, an aggregate that reads an outer query is a model
restriction, and then, when {lit}`misuse` is false, a listed aggregate is its value by index; with
{lit}`misuse` true, or for a call that is not listed, the call is {name}`callOperand`. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_arms] theorem resolveOperand_arm_call (name : String) (arguments : List Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.call name arguments) = (do
    let resolved ← resolveArguments dqs scope shapes misuse 0 arguments
    if aggregateCall (.call name arguments) && resolved.readsUnder shapes shapes.outer then
      throw (.restriction [] .outerAggregate)
    match misuse, (Syntax.Expr.call name arguments).indexIn shapes.aggregates with
    | false, some index => .ok (.aggregateValue index, none)
    | _, _ => callOperand scope misuse name arguments resolved) := by
  simp only [resolveOperand, resolveOperandTraced, resolveArguments, traced_drop]
  cases (resolveArgumentsTraced dqs scope shapes misuse 0 arguments).drop <;> simp [traced_drop]
  all_goals repeat' split
  all_goals simp_all [traced_drop]


/-- For every call of a function on {lit}`*`: when {lit}`misuse` is false, a listed aggregate is its
value by index; with {lit}`misuse` true, or for a call that is not listed, it is an aggregate misuse or
the issue of a star call. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_arms] theorem resolveOperand_arm_callStar (name : String) :
    resolveOperand dqs scope shapes misuse (.callStar name) = (
    match misuse, (Syntax.Expr.callStar name).indexIn shapes.aggregates with
    | false, some index => .ok (.aggregateValue index, none)
    | _, _ => .error (if aggregateCall (.callStar name) then aggregateIssue misuse name else starCallIssue name)) := by
  simp only [resolveOperand, resolveOperandTraced]
  repeat' split
  all_goals simp_all [traced_drop]

/-- For every constant: the null literal has the value null and no affinity. Proof sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveOperand_arm_null :
    resolveOperand dqs scope shapes misuse .null = .ok (.literal .null, none) := by rfl

/-- For every text literal: its bytes as a text value. Proof sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveOperand_arm_string (bytes : List UInt8) :
    resolveOperand dqs scope shapes misuse (.string bytes) = .ok (.literal (.text bytes), none) := by rfl

/-- For every blob literal: its bytes as a blob value. Proof sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveOperand_arm_blob (bytes : List UInt8) :
    resolveOperand dqs scope shapes misuse (.blob bytes) = .ok (.literal (.blob bytes), none) := by rfl

/-- For every parameter: the parameter of its number. Proof sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveOperand_arm_parameter (number : Nat) :
    resolveOperand dqs scope shapes misuse (.parameter number) = .ok (.parameter number, none) := by rfl

/-- For every {lit}`EXISTS`: it names a subquery that resolution resolved before, else it is a model
restriction. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_arms] theorem resolveOperand_arm_exists (index : Nat) :
    resolveOperand dqs scope shapes misuse (.exists index) = (match shapes.find index with
    | some _ => .ok (.exists index, none)
    | none => .error (.restriction [] .subqueryHere)) := by
  simp only [resolveOperand, resolveOperandTraced]
  cases shapes.find index <;> simp [traced_drop]

/-- For every scalar subquery: it has the affinity of its result column. Proof sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveOperand_arm_subquery (index : Nat) :
    resolveOperand dqs scope shapes misuse (.subquery index) =
    (shapes.column index).map fun shape => (.subquery index, shape.affinity) := by rfl

/-- For every {lit}`IN` over a list: the operand and the list resolve, and the comparison uses the
affinity and the collation of the operand, except that a list of one constant value with an explicit
collation is {lit}`x = +c`. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_arms] theorem resolveOperand_arm_inList (operand : Syntax.Expr) (values : List Syntax.Expr) (negated : Bool) :
    resolveOperand dqs scope shapes misuse (.inList operand values negated) = (do
    let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
    let resolved ← resolveArguments dqs scope shapes misuse 0 values
    match values, resolved with
    | [value], .cons element .nil =>
      if value.explicitCollation.isSome && (element.lowestRead shapes).isNone &&
          !element.any Resolved.Expr.namesSubquery && !element.readsClock then
        -- SQLite's parser reads `x IN (c)` for one constant `c` as `x = +c`.
        let compared := .compare .eq a.2 a.1 element (comparisonCollation scope operand value)
        .ok (if negated then .not compared else compared, none)
      else .ok (.inList a.1 resolved a.2 (operand.collationIn scope) negated, none)
    | _, _ => .ok (.inList a.1 resolved a.2 (operand.collationIn scope) negated, none)) := by
  simp only [resolveOperand, resolveOperandTraced, resolveArguments, inListTraced, traced_drop]
  cases (resolveOperandTraced dqs scope shapes misuse operand).drop <;> simp [traced_drop]
  cases (resolveArgumentsTraced dqs scope shapes misuse 0 values).drop <;> simp [traced_drop]
  all_goals repeat' split
  all_goals simp_all [traced_drop]

/-- For every {lit}`BETWEEN`: it is {lit}`x >= a AND x <= b`, negated when written with {lit}`NOT`. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_between (operand low high : Syntax.Expr) (negated : Bool) :
    resolveOperand dqs scope shapes misuse (.between operand low high negated) = (do
    let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
    let l ← (resolveOperand dqs scope shapes misuse low).mapError (·.under [1])
    let h ← (resolveOperand dqs scope shapes misuse high).mapError (·.under [2])
    let both := Resolved.Expr.and (.compare .ge (comparisonAffinity a.2 l.2) a.1 l.1 (comparisonCollation scope operand low))
      (.compare .le (comparisonAffinity a.2 h.2) a.1 h.1 (comparisonCollation scope operand high))
    .ok (if negated then .not both else both, none)) := by
  simp only [resolveOperand, resolveOperandTraced, betweenTraced, traced_drop]

/-- For every {lit}`CASE`: its operands are the arguments of {lit}`iif`. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_caseOf (operands : List Syntax.Expr) (hasBase : Bool) :
    resolveOperand dqs scope shapes misuse (.caseOf operands hasBase) = (do
    let arguments ← resolveCase dqs scope shapes misuse hasBase none 0 operands
    .ok (.scalar .iif arguments, none)) := by
  simp only [resolveOperand, resolveOperandTraced, resolveCase, traced_drop]

/-- For every {lit}`||`: the scalar function of the operator over both operands. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_concatenate (left right : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.concatenate left right) = (do
    let a ← (resolveOperand dqs scope shapes misuse left).mapError (·.under [0])
    let b ← (resolveOperand dqs scope shapes misuse right).mapError (·.under [1])
    .ok (.scalar .pipes (.cons a.1 (.cons b.1 .nil)), none)) := by
  simp only [resolveOperand, resolveOperandTraced, traced_drop]

/-- For every {lit}`RAISE`: it is an error outside a trigger's statements. Proof sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveOperand_arm_raise (kind : Syntax.RaiseKind) (message : Option Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.raise kind message) = .error (.prepare .raiseOutsideTrigger) := by rfl

/-- For every {lit}`IN` over a query: the operand resolves, and the comparison uses the affinity of
{name}`comparisonAffinity` and the collation of {name}`inCollation`. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveOperand_arm_inQuery (operand : Syntax.Expr) (index : Nat) (negated : Bool) :
    resolveOperand dqs scope shapes misuse (.inQuery operand index negated) = (do
    let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
    let shape ← shapes.column index
    .ok (.inQuery a.1 index (comparisonAffinity a.2 shape.affinity) (inCollation scope operand shape) negated, none)) := by
  simp only [resolveOperand, resolveOperandTraced, inQueryTraced, traced_drop]

/-- For no arguments: nothing resolves. Proof sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveArguments_arm_nil (index : Nat) :
    resolveArguments dqs scope shapes misuse index [] = .ok .nil := by rfl

/-- For an argument and the rest: each resolves in written order, the issue of argument {lit}`k` at
{lit}`[1, k]`. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_arms] theorem resolveArguments_arm_cons (index : Nat) (argument : Syntax.Expr) (rest : List Syntax.Expr) :
    resolveArguments dqs scope shapes misuse index (argument :: rest) = (do
    let a ← (resolveOperand dqs scope shapes misuse argument).mapError (·.under [1, index])
    let tail ← resolveArguments dqs scope shapes misuse (index + 1) rest
    .ok (.cons a.1 tail)) := by
  simp only [resolveArguments, resolveArgumentsTraced, resolveOperand, traced_drop]

/-- For no operands: nothing resolves. Proof sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveCase_arm_nil (needsBase : Bool) (base : Option (Syntax.Expr × Operand)) (index : Nat) :
    resolveCase dqs scope shapes misuse needsBase base index [] = .ok .nil := by rfl

/-- For an operand and the rest of a {lit}`CASE`: the base comes first when it is needed, a
{lit}`WHEN` value is compared with the base as {lit}`=` compares them, and every other operand is
kept as it is. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_arms] theorem resolveCase_arm_cons (needsBase : Bool) (base : Option (Syntax.Expr × Operand)) (index : Nat)
    (operand : Syntax.Expr) (rest : List Syntax.Expr) :
    resolveCase dqs scope shapes misuse needsBase base index (operand :: rest) = (do
    let resolved ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0, index])
    if needsBase then resolveCase dqs scope shapes misuse false (some (operand, resolved)) (index + 1) rest
    else
      let isWhen := (index - (if base.isSome then 1 else 0)) % 2 == 0 && !rest.isEmpty
      let item := match base, isWhen with
        | some (written, value), true =>
          .compare .eq (comparisonAffinity value.2 resolved.2) value.1 resolved.1 (comparisonCollation scope written operand)
        | _, _ => resolved.1
      let tail ← resolveCase dqs scope shapes misuse false base (index + 1) rest
      .ok (.cons item tail)) := by
  simp only [resolveCase, resolveCaseTraced, resolveOperand, traced_drop]
  cases (resolveOperandTraced dqs scope shapes misuse operand).drop <;> simp [traced_drop]
  all_goals repeat' split
  all_goals simp_all [traced_drop, caseWhenTraced]

/-- For every time keyword: the clock value of the statement. Proof sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveOperand_arm_currentTime (keyword : String) :
    resolveOperand dqs scope shapes misuse (.currentTime keyword) = .ok (.now (timeKeywordNamed keyword), none) := by rfl

/-! Resolving an operand discards only the name trace. -/

/-- For every operand: the projection of its traced form is {name}`resolveOperand`. Plain words: the two
sides are the same function. Proof sketch: the definition. -/
theorem resolveOperandTraced_drop (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (misuse : Bool)
    (expression : Syntax.Expr) :
    (resolveOperandTraced dqs scope shapes misuse expression).drop = resolveOperand dqs scope shapes misuse expression := by rfl

/-- For every successful operand resolution the last visit retains the
original expression, its scope, the actual resolved expression and affinity.
Proof sketch: split the expression cases and apply the successful visit rule to each arm. -/
theorem resolveOperandTraced_last (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (misuse : Bool) (written : Syntax.Expr) (bound : Operand)
    (ok : (resolveOperandTraced dqs scope shapes misuse written).drop = .ok bound) :
    (resolveOperandTraced dqs scope shapes misuse written).log.toList.getLast? =
      some ⟨[], .operand scope written bound⟩ := by
  unfold resolveOperandTraced at ok ⊢
  cases written <;> try exact Traced.last_retain _ _ _ ok
  rename_i operand
  cases operand <;> exact Traced.last_retain _ _ _ ok

end Belay.Sqlite.Model
