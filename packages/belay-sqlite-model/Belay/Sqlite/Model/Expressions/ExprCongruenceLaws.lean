module

public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.ExprFault
import all Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.Truth

import Belay.Sqlite.Model.Forms.ExprAnyLaws

import Belay.Sqlite.Model.Forms.TraversalLaws

public section

set_option doc.verso true

/-! Expression congruence from the primitive observations of each node. -/

namespace Belay.Sqlite.Model.Resolved

/-- For either polarity and any affinity and collation, permuting the candidates preserves
{name}`inValue`. A permutation preserves emptiness and both existential tests. -/
theorem inValue_perm (a : Option Affinity) (c : Collation) (negated : Bool) (x : Value)
    {xs ys : List Value} (h : xs.Perm ys) :
    inValue a c negated x xs = inValue a c negated x ys := by
  simp only [inValue, h.isEmpty_eq, h.any_eq]

/-- For two contexts and rows, the primitive reads of a node agree as follows.
Columns read equal cells; parameters read equal bound values; counters read equal optional
integers; aggregate slots read equal values. Clock keywords and date calls require equal clocks.
Existence reads equal emptiness flags and faults. Scalar subqueries read equal first cells
and equal faults after first-row certainty is considered. Membership reads permutations of the first-column
values and equal faults after row-set certainty is considered. Other nodes require nothing here;
{name}`Expr.any` checks their operands separately. For example, a literal needs no context
agreement. Use a constant-false mask with {name}`Expr.any` to allow every node. -/
def Expr.ReadsAgree (first second : EvalContext) (row other : List Value) : Expr → Prop
  | .column position => row.getD position .null = other.getD position .null
  | .now _ | .date .. => first.clock = second.clock
  | .parameter number => parameterValue first.parameters number = parameterValue second.parameters number
  | .counter kind => first.counters.read kind = second.counters.read kind
  | .aggregateValue index => first.aggregates.getD index .null = second.aggregates.getD index .null
  | .exists index =>
    let a := first.subqueries index row
    let b := second.subqueries index other
    a.rows.isEmpty = b.rows.isEmpty ∧ a.fault = b.fault
  | .subquery index =>
    let a := first.subqueries index row
    let b := second.subqueries index other
    (a.rows.head?.bind List.head?).getD .null = (b.rows.head?.bind List.head?).getD .null ∧
      (if a.firstCertain then a.fault else .may) = (if b.firstCertain then b.fault else .may)
  | .inQuery _ index .. =>
    let a := first.subqueries index row
    let b := second.subqueries index other
    (a.rows.filterMap List.head?).Perm (b.rows.filterMap List.head?) ∧
      (if a.rowsCertain then a.fault else .may) = (if b.rowsCertain then b.fault else .may)
  | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .cast .. | .coalesce .. | .json .. | .scalar .. | .inList .. => True

/-- For any two contexts and rows, mask and expression: if {name}`Expr.ReadsAgree`
holds for every node the mask allows, and {name}`Expr.any` finds no forbidden node in the
expression, its value/fault pair and JSON subtype agree. A constant-false mask allows every
node; a column bound can allow only reads below a row width.
Proof sketch: use mutual induction over expressions and arguments. Combine equal operand
results; retain individual argument results for
lazy scalar calls and the argument values read by the JSON subtype calculation. -/
theorem Expr.evaluate_congr (first second : EvalContext) (row other : List Value)
    (forbidden : Expr → Bool) (agree : ∀ node, forbidden node = false → Expr.ReadsAgree first second row other node)
    (expression : Expr) (allowed : expression.any forbidden = false) :
    expression.evaluate first row = expression.evaluate second other ∧
      expression.givesJson first row = expression.givesJson second other := by
  induction expression using Expr.rec
    (motive_2 := fun arguments => arguments.any forbidden = false →
      arguments.evaluate first row = arguments.evaluate second other ∧
        arguments.givesJson first row = arguments.givesJson second other ∧
        ∀ head tail, arguments = .cons head tail → head.evaluate first row = head.evaluate second other ∧
          tail.evaluate first row = tail.evaluate second other)
  all_goals try rw [Expr.any_step] at allowed
  case json function arguments ih =>
    have same := ih (Bool.or_eq_false_iff.mp allowed).2
    refine ⟨by simp only [Expr.evaluate, same.1, same.2], ?_⟩
    have values := congrArg Prod.fst same.1
    cases function <;> try rfl
    rcases arguments with _ | ⟨json, _ | ⟨path, _ | ⟨_, _⟩⟩⟩ <;> try rfl
    simp only [Arguments.evaluate, List.cons.injEq] at values
    simp only [Expr.givesJson, values.1, values.2.1]
  case scalar function arguments ih =>
    have same := ih (Bool.or_eq_false_iff.mp allowed).2
    cases function
    case iif =>
      rcases arguments with _ | ⟨condition, rest⟩
      · simp [Expr.evaluate, Expr.givesJson]
      · have parts := same.2.2 condition rest rfl
        simp [Expr.evaluate, Expr.givesJson, parts.1, parts.2]
    all_goals simp [Expr.evaluate, Expr.givesJson, same.1]
  case column position =>
    have same := agree (.column position) allowed
    simp only [Expr.ReadsAgree] at same
    exact ⟨congrArg (fun value => (value, Fault.none)) same, rfl⟩
  case now keyword =>
    have same := agree (.now keyword) allowed
    simp only [Expr.ReadsAgree] at same
    simp [Expr.evaluate, Expr.givesJson, same]
  case parameter number =>
    have same := agree (.parameter number) allowed
    simp only [Expr.ReadsAgree] at same
    simp [Expr.evaluate, Expr.givesJson, same]
  case counter kind =>
    have same := agree (.counter kind) allowed
    simp only [Expr.ReadsAgree] at same
    simp [Expr.evaluate, Expr.givesJson, same]
  case aggregateValue index =>
    have same := agree (.aggregateValue index) allowed
    simp only [Expr.ReadsAgree] at same
    exact ⟨congrArg (fun value => (value, Fault.none)) same, rfl⟩
  case «exists» index =>
    have same := agree (.exists index) allowed
    simp only [Expr.ReadsAgree] at same
    simp [Expr.evaluate, Expr.givesJson, same.1, same.2]
  case subquery index =>
    have same := agree (.subquery index) allowed
    simp only [Expr.ReadsAgree] at same
    simp [Expr.evaluate, Expr.givesJson, same.1, same.2]
  case inQuery operand index affinity collation negated ih =>
    obtain ⟨top, below⟩ := Bool.or_eq_false_iff.mp allowed
    have same := agree (.inQuery operand index affinity collation negated) top
    simp only [Expr.ReadsAgree] at same
    simp [Expr.evaluate, Expr.givesJson, (ih below).1, inValue_perm _ _ _ _ same.1, same.2]
  case date function arguments ih =>
    obtain ⟨top, below⟩ := Bool.or_eq_false_iff.mp allowed
    have same := agree (.date function arguments) top
    simp only [Expr.ReadsAgree] at same
    simp [Expr.evaluate, Expr.givesJson, (ih below).1, same]
  case cons =>
    rename_i allowed
    rw [Arguments.any_step] at allowed
    simp_all [Arguments.evaluate, Arguments.givesJson]
  all_goals simp_all [Expr.evaluate, Arguments.evaluate, Expr.givesJson,
      Arguments.givesJson]

/-- Whether a node reads a clock, counter, aggregate slot or subquery, rather than only
its row or parameters. Every date call counts as a clock read. Other nodes return false;
{name}`Expr.any` checks their operands. For example, an arithmetic node returns false even
when a nested operand reads the clock. Use {name}`Expr.any` for the whole expression. -/
def Expr.readsBeyondRowAndParameters : Expr → Bool
  | .now _ | .date .. | .counter _ | .aggregateValue _ | .exists _ | .subquery _ | .inQuery .. => true
  | .column _ | .literal _ | .parameter _ | .compare .. | .and .. | .or .. | .not _
  | .isNull .. | .arithmetic .. | .cast .. | .coalesce .. | .json .. | .scalar .. | .inList .. => false

/-- For every expression with no node accepted by {name}`Expr.readsBeyondRowAndParameters`,
two contexts with equal parameter lists give the same value/fault pair and JSON subtype over
any one row. This includes arithmetic, casts, scalar and JSON calls; it does not imply that
the expression has no fault.
Proof sketch: equal parameters and the same row give every admitted primitive read. -/
theorem Expr.evaluate_rowAndParameters (expression : Expr)
    (localReads : expression.any Expr.readsBeyondRowAndParameters = false)
    (first second : EvalContext) (row : List Value) (parameters : first.parameters = second.parameters) :
    expression.evaluate first row = expression.evaluate second row ∧
      expression.givesJson first row = expression.givesJson second row := by
  apply Expr.evaluate_congr first second row row Expr.readsBeyondRowAndParameters _ expression localReads
  intro node allowed
  cases node <;> simp_all [Expr.readsBeyondRowAndParameters, Expr.ReadsAgree]

/-- For every expression and row, two contexts give the same value and JSON tag if they
have equal clocks, parameters, counters and aggregates, and return the same subquery result
at every index on that row. Proof sketch: each primitive read agrees, so
{name}`Expr.evaluate_congr` gives both conclusions after projection. -/
theorem Expr.eval_of_same_reads {a b : EvalContext} {row : List Value}
    (h :
      a.clock = b.clock ∧ a.parameters = b.parameters ∧ a.counters = b.counters ∧
      a.aggregates = b.aggregates ∧ ∀ i, a.subqueries i row = b.subqueries i row) (e : Expr) :
    e.eval a row = e.eval b row ∧ e.givesJson a row = e.givesJson b row := by
  obtain ⟨clock, params, counts, slots, reads⟩ := h
  have eq := Expr.evaluate_congr a b row row (fun _ => false) (by
    intro node _
    cases node <;> simp [Expr.ReadsAgree, clock, params, counts, slots, reads]) e (Expr.any_false e)
  exact ⟨congrArg Prod.fst eq.1, eq.2⟩

/-- For every context, row, replacement lookup and expression node, the original and
updated contexts agree on the node's reads if the node reads no subquery or if the
two lookups give the same result for its subquery index on that row.
Proof sketch: split on the node and rewrite the three subquery readers with the
supplied equality. -/
theorem Expr.readsAgree_of_lookup (ctx : EvalContext) (row : List Value)
    (lookup : Nat → List Value → SubqueryRun) (node : Expr)
    (same : match node with
      | .exists i | .subquery i | .inQuery _ i .. => ctx.subqueries i row = lookup i row
      | .column _ | .literal _ | .now _ | .compare .. | .and .. | .or .. | .not _
      | .isNull .. | .arithmetic .. | .cast .. | .coalesce .. | .json .. | .scalar ..
      | .date .. | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => True) :
    Expr.ReadsAgree ctx { ctx with subqueries := lookup } row row node := by
  cases node <;> simp_all [Expr.ReadsAgree]

end Belay.Sqlite.Model.Resolved
