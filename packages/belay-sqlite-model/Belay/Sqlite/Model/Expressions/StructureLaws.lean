module

public import Belay.Sqlite.Model.Expressions.ExprEval
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec
import Belay.Sqlite.Model.Expressions.CallSafetyLaws
import Belay.Sqlite.Model.Forms.FormLaws
import all Belay.Sqlite.Model.Expressions.ExprEval
import all Belay.Sqlite.Model.Expressions.Operations

public section

set_option doc.verso true

/-! Expression congruence from the primitive observations of each node. -/

namespace Belay.Sqlite.Model.Resolved
/-! Expressions whose values depend only on row cells. -/

/-- Whether the value of an expression does not depend on the context in which it is evaluated: the clock,
the parameters, the counters and the subqueries. For example, {lit}`lower(a)` is context-free, and
{lit}`a + ?1` is not. A stored expression must be context-free, because the backfill evaluates it in the
context of one statement and a lookup evaluates it in the context of another. -/
def Expr.ContextFree (expression : Expr) : Prop :=
  ∀ (first second : EvalContext) (cells : List Value), expression.eval first cells = expression.eval second cells

/-- Evaluation of a context-free expression is invariant at fixed cells.
Proof sketch: specialize the defining universal property. -/
theorem Expr.ContextFree.eval_eq {expression : Expr} (free : expression.ContextFree)
    (first second : EvalContext) (cells : List Value) :
    expression.eval first cells = expression.eval second cells := free first second cells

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

/-! A row-only expression has the same value in every context.
The kernel can evaluate the syntactic test with {lit}`decide +kernel`. -/


/-- Whether a node of a resolved expression reads anything other than its row: the clock, a counter, an
aggregate value, a subquery or a parameter ({name}`Expr.readsBeyondRowAndParameters`, or a parameter).
Other nodes return false; {name}`Expr.any` checks their operands. For example, the column node of
{lit}`lower(email)` returns false, and the node of {lit}`?1` returns true. -/
def Expr.readsBeyondRow (node : Expr) : Bool :=
  node.readsBeyondRowAndParameters || node matches .parameter _

/-- For every resolved expression with no node that {name}`Expr.readsBeyondRow` finds, the expression is
context-free ({name}`Expr.ContextFree`): every two evaluation contexts give it the same value on every row.
Proof sketch: {name}`Expr.evaluate_congr` with the nodes of {name}`Expr.readsBeyondRow` masked; every node
that remains reads only the row. -/
theorem Expr.contextFree_of_rowOnly {expression : Expr} (rowOnly : expression.any Expr.readsBeyondRow = false) :
    expression.ContextFree := by
  intro first second cells
  refine congrArg Prod.fst (Expr.evaluate_congr first second cells cells Expr.readsBeyondRow ?_ expression
    rowOnly).1
  intro node allowed
  cases node <;> simp_all [Expr.readsBeyondRow, Expr.readsBeyondRowAndParameters, Expr.ReadsAgree]

/-! A row without subquery faults or uncertain reads can evaluate expressions
that have no fallible calls without a fault. -/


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
    (first | rw [Expr.any_step] at plain | rename_i allowed; rw [Arguments.any_step] at allowed) <;>
    simp_all [Expr.isFallibleCall_step, Expr.evaluate, Arguments.evaluate, Fault.join, Fault.soften,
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

/-- On each row an expression with neither a fallible call nor a subquery has no fault.
Replace the unused subquery reader by a quiet reader and apply the plain-expression law. -/
theorem Expr.fault_without_subqueries (ctx : EvalContext) (row : List Value) (e : Expr)
    (plain : e.any Expr.isFallibleCall = false) (clean : e.any Expr.namesSubquery = false) :
    (e.evaluate ctx row).2 = .none := by
  let other := { ctx with subqueries := (EvalContext.plain ctx.clock).subqueries }
  have eq := Expr.evaluate_congr ctx other row row Expr.namesSubquery
    (fun node ok => by cases node <;> simp_all [Expr.namesSubquery_step, Expr.ReadsAgree, other])
    e clean
  rw [eq.1]
  exact e.fault_of_plain_at other row (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) plain

/-- At every row, quietness means that each lookup is faultless.
Proof sketch: unfold the predicate. -/
theorem EvalContext.quietAt_iff (ctx : EvalContext) (row : List Value) :
    ctx.QuietAt row ↔ ∀ i, (ctx.subqueries i row).fault = .none := by rfl

/-- At every row, certainty requires both flags for each lookup.
Proof sketch: unfold the predicate. -/
theorem EvalContext.certainAt_iff (ctx : EvalContext) (row : List Value) :
    ctx.CertainAt row ↔ ∀ i, (ctx.subqueries i row).firstCertain = true ∧
      (ctx.subqueries i row).rowsCertain = true := by rfl

/-- A context is quiet exactly when every subquery lookup on every row is faultless.
Proof sketch: unfold quietness. -/
theorem EvalContext.quiet_iff (ctx : EvalContext) :
    ctx.Quiet ↔ ∀ i row, (ctx.subqueries i row).fault = .none := by rfl

end Belay.Sqlite.Model.Resolved
