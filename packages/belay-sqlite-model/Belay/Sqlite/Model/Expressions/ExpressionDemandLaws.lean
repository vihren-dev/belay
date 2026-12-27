module
public import Belay.Sqlite.Model.Expressions.StepExpressions
import Belay.Sqlite.Model.Values
import all Belay.Sqlite.Model.Expressions.StepExpressions

public section

set_option doc.verso true

/-! Changing an unread clock cannot affect expression evaluation. -/

namespace Belay.Sqlite.Model.Resolved.TimedRow

variable {α β : Type} {a b : StepClock.Source}

/-- For any sources and evaluations, consider each starting clock.
If the first source has a reading at {name}`StepClock.question` that differs
from the second lookup, nothing is required. Otherwise, on success both
runs return the same value and clock and the question stays unchanged.
An ordinary fault must recur unchanged. A missing input names the current
question and the first source lacks its reading. In that case the second
run must report the same missing input if its reading is absent and is
unconstrained if its reading is present. -/
@[expose] def LocalEval (a b : StepClock.Source) (x y : Eval α) : Prop :=
  ∀ s, (a s.question = none ∨ a s.question = b s.question) →
    match x s with
    | .ok (v, t) => y s = .ok (v, t) ∧ t.question = s.question
    | .error (.fault f) => y s = .error (.fault f)
    | .error (.missing i) => i = s.question.id ∧ a s.question = none ∧
        (b s.question = none → y s = .error (.missing i))

/-- For any two sources and any constant, returning that constant in
both runs satisfies {name}`LocalEval`. Proof sketch: each return preserves
the starting clock, hence its question. -/
theorem LocalEval.ret (x : α) : LocalEval a b (pure x) (pure x) :=
  fun _ _ => ⟨rfl, rfl⟩

/-- For any two sources and any ordinary fault, raising that fault in
both runs satisfies {name}`LocalEval`. Proof sketch: both computations
reduce to the same fault independently of the clock. -/
theorem LocalEval.fault (f : Fault) :
    LocalEval a b (throw (.fault f) : Eval α) (throw (.fault f)) :=
  fun _ _ => rfl

/-- For any two sources, reading the step state in both runs satisfies
{name}`LocalEval`. Proof sketch: both reads return the starting clock as
their value and unchanged final state. -/
theorem LocalEval.state : LocalEval a b (get : Eval (StepClock Value)) get :=
  fun _ _ => ⟨rfl, rfl⟩

/-- Two consecutive local evaluations are local when the second one
is local for every intermediate result. Proof sketch: only success
reaches the continuation, with the same question and state. -/
theorem LocalEval.bind {x y : Eval α} {f g : α → Eval β}
    (first : LocalEval a b x y) (later : ∀ v, LocalEval a b (f v) (g v)) :
    LocalEval a b (x >>= f) (y >>= g) := by
  intro s agree
  have h := first s agree
  change (match (x s).bind (fun z => f z.1 z.2) with
    | .ok (v, t) => (y s).bind (fun z => g z.1 z.2) = .ok (v, t) ∧ t.question = s.question
    | .error (.fault e) => (y s).bind (fun z => g z.1 z.2) = .error (.fault e)
    | .error (.missing i) => i = s.question.id ∧ a s.question = none ∧
        (b s.question = none → (y s).bind (fun z => g z.1 z.2) = .error (.missing i)))
  cases eq : x s with
  | error e =>
    cases e with
    | fault => rw [eq] at h; rw [h]; rfl
    | missing =>
      rw [eq] at h
      exact ⟨h.1, h.2.1, fun miss => by rw [h.2.2 miss]; rfl⟩
  | ok pair =>
    rcases pair with ⟨v,t⟩
    rw [eq] at h
    rw [h.1]
    have k := later v t (by rwa [h.2])
    rw [h.2] at k
    exact k

variable (ctx : EvalContext) (cells : List Value) (cached : List Nat → Expr → Bool)

/-- Clock reads remain local when the expression can use a cached value.
Proof sketch: both sources use the same cache predicate and site. -/
private theorem timed_local (site : List Nat) (expr : Expr) {x y}
    (ok : StepClock.LocalRead a b x y) :
    LocalEval a b (TimedRow.mk ctx cells a cached |>.timed site expr x)
      (TimedRow.mk ctx cells b cached |>.timed site expr y) := by
  intro s agree
  have localRead : StepClock.LocalRead a b
      (fun t => if cached site expr then t.once site x else x t)
      (fun t => if cached site expr then t.once site y else y t) := by
    split <;> first | exact ok.once site | exact ok
  have h := localRead s agree
  dsimp only at h
  simp only [timed]
  split at h
  · rename_i v t eq
    rw [eq, h.1]
    exact ⟨rfl, h.2⟩
  · rename_i i eq
    rw [eq]
    exact ⟨h.1, h.2.1, fun miss => by rw [h.2.2 miss]⟩

/-- The selector uses only the ordinary context and cells. -/
private theorem selector_local (e : Expr) :
    LocalEval a b (TimedRow.mk ctx cells a cached |>.selector e)
      (TimedRow.mk ctx cells b cached |>.selector e) := by
  simp only [selector]
  split <;> first | apply LocalEval.ret | apply LocalEval.bind (LocalEval.fault _); intro; apply LocalEval.ret

/-- For every context, cell list, cache predicate, pair of sources,
site and expression, the two runs of {name}`resolve` differing only in
source satisfy {name}`LocalEval`. This imposes no condition when the
first current reading is present and differs from the second lookup.
A missing input in the first run leaves the second run unconstrained
if the second source supplies that reading.
Proof sketch: induct over the mutual traversal of expressions, arguments
and conditional branches. Compose reads at the same question. The cache
and branch selectors agree until a missing reading is encountered. -/
theorem resolve_local (a b : StepClock.Source) (site : List Nat) (expr : Expr) :
    LocalEval a b (TimedRow.mk ctx cells a cached |>.resolve site expr)
      (TimedRow.mk ctx cells b cached |>.resolve site expr) := by
  let l := TimedRow.mk ctx cells a cached
  let r := TimedRow.mk ctx cells b cached
  induction site, expr using TimedRow.resolve.induct l
    (motive_2 := fun site args => LocalEval a b (l.branch site args) (r.branch site args))
    (motive_3 := fun site args => LocalEval a b (l.arguments site args) (r.arguments site args))
  all_goals
    try simp only [l, r] at *
    first
      | rw [resolve.eq_def, resolve.eq_def]
      | rw [branch.eq_def, branch.eq_def]
      | rw [arguments.eq_def, arguments.eq_def]
    try dsimp only
    repeat' first
      | assumption
      | apply LocalEval.ret
      | apply LocalEval.state
      | apply LocalEval.fault
      | apply selector_local
      | refine LocalEval.bind ?_ (fun _ => ?_)
      | apply timed_local; first | apply StepClock.local_demand | apply StepClock.local_date
      | split

/-- For any input and result types, sources, actions and input list,
if the two actions satisfy {name}`LocalEval` for every input, so do their
{name}`List.mapM` traversals. If locality fails for even one input, including
one outside the list, the theorem requires nothing.
Proof sketch: induct on the list and use {name}`LocalEval.bind` to compose
the first action with the remaining actions. -/
theorem LocalEval.mapM {f g : α → Eval β} (xs : List α)
    (ok : ∀ x, LocalEval a b (f x) (g x)) : LocalEval a b (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact .ret _
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact .bind (ok x) fun _ => .bind ih fun _ => .ret _

/-- For every context, cell list, cache predicate, pair of sources,
site and expression, the two runs of {name}`project` differing only in
source satisfy {name}`LocalEval`. This imposes no condition when the
first current reading is present and differs from the second lookup.
A missing input in the first run leaves the second run unconstrained
if the second source supplies that reading.
Proof sketch: use {name}`resolve_local` and {name}`LocalEval.bind` since
evaluation after resolution needs no further reading. -/
theorem project_local (a b : StepClock.Source) (site : List Nat) (expr : Expr) :
    LocalEval a b (TimedRow.mk ctx cells a cached |>.project site expr)
      (TimedRow.mk ctx cells b cached |>.project site expr) := by
  simp only [project]
  exact .bind (resolve_local ctx cells cached a b site expr) fun _ => .ret _

end Belay.Sqlite.Model.Resolved.TimedRow
