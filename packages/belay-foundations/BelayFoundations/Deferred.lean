set_option doc.verso true

namespace BelayFoundations
/-! Pure partial evaluation. The index is shared by every dependent operand. -/

/-- A known result can be reused. Pending retains a total computation. -/
inductive Deferred (X A : Type) where
  /-- A constant, usable even if no index is available. -/
  | known (value : A)
  /-- A function to run once the index is supplied. -/
  | pending (compute : X → A)

namespace Deferred
variable {X A B C : Type}

/-- Interpret a value for one assignment. -/
def eval : Deferred X A → X → A
  | .known a => fun _ => a
  | .pending f => f

/-- Apply any pure function immediately when its argument is known. -/
def map (f : A → B) : Deferred X A → Deferred X B
  | .known a => .known (f a)
  | .pending g => .pending (fun x => f (g x))

/-- A dependent continuation reads the same assignment as its input. -/
def bind (v : Deferred X A) (f : A → Deferred X B) : Deferred X B :=
  match v with
  | .known a => f a
  | .pending g => .pending (fun x => (f (g x)).eval x)

/-- Lift ordinary binary operations with immediate evaluation on two constants. -/
def lift₂ (f : A → B → C) (a : Deferred X A) (b : Deferred X B) :=
  a.bind fun u => b.map (f u)

/-- Use ordinary addition syntax for deferred numbers. -/
instance [Add A] : Add (Deferred X A) := ⟨lift₂ (· + ·)⟩

/-- A pending equality returns a deferred Boolean. -/
def equal [DecidableEq A] (a b : Deferred X A) := lift₂ (fun u v => decide (u = v)) a b

/-- Thunks prevent strict evaluation of an unused branch. -/
def branch (c : Deferred X Bool) (t e : Unit → Deferred X A) :=
  c.bind fun b => if b then t () else e ()

/-- Every index gives the stored constant. -/
@[simp] theorem eval_known (a : A) (x : X) : (known a).eval x = a := rfl
/-- Every pending function runs on exactly the supplied index. -/
@[simp] theorem eval_pending (f : X → A) (x : X) : (pending f).eval x = f x := rfl

/-- At every index mapping applies the function to the evaluated input. Split on the input form. -/
@[simp] theorem eval_map (f : A → B) (v : Deferred X A) (x : X) :
    (v.map f).eval x = f (v.eval x) := by cases v <;> rfl

/-- At every index binding uses that index for both the input and continuation. Split on the input form. -/
@[simp] theorem eval_bind (v : Deferred X A) (f : A → Deferred X B) (x : X) :
    (v.bind f).eval x = (f (v.eval x)).eval x := by cases v <;> rfl

/-- At every index a lifted binary operation sees both operands at that same index.
Apply the bind and map equations. -/
@[simp] theorem eval_lift₂ (f : A → B → C) (a : Deferred X A) (b : Deferred X B) (x : X) :
    (lift₂ f a b).eval x = f (a.eval x) (b.eval x) := by simp [lift₂]

/-- At every index deferred addition returns the sum of the two evaluations. -/
@[simp] theorem eval_add [Add A] (a b : Deferred X A) (x : X) :
    (a + b).eval x = a.eval x + b.eval x := eval_lift₂ (· + ·) a b x

/-- At every index deferred equality decides equality of the two evaluations. -/
@[simp] theorem eval_equal [DecidableEq A] (a b : Deferred X A) (x : X) :
    (equal a b).eval x = decide (a.eval x = b.eval x) := by simp [equal]

/-- At every index a true condition yields the first branch evaluated there.
A false condition yields the second branch evaluated there. -/
@[simp] theorem eval_branch (c : Deferred X Bool) (t e : Unit → Deferred X A) (x : X) :
    (branch c t e).eval x = if c.eval x then (t ()).eval x else (e ()).eval x := by
  simp only [branch, eval_bind]
  split <;> rfl

/-- Explicitly certify a constant once a world-independent result is proved. -/
def certify (v : Deferred X A) (a : A) (_ : ∀ x, v.eval x = a) : Deferred X A := .known a

/-- Given agreement with a constant at every index, certification preserves the evaluation function. -/
theorem certify_ok (v : Deferred X A) (a : A) (h : ∀ x, v.eval x = a) :
    (v.certify a h).eval = v.eval := funext fun x => (h x).symm

/-- Exhaustive specialization for a single Boolean index. -/
def collapse [DecidableEq A] (v : Deferred Bool A) : Deferred Bool A :=
  let a := v.eval false
  if a = v.eval true then .known a else v

/-- For every Boolean-indexed value, specializing equal branches preserves the evaluation function. -/
theorem collapse_ok [DecidableEq A] (v : Deferred Bool A) :
    v.collapse.eval = v.eval := by
  unfold collapse
  dsimp only
  split
  · rename_i h
    funext x
    cases x
    · rfl
    · exact h
  · rfl

/-- For every deferred value and every index, comparing the value with itself
evaluates to true, even if the comparison remains pending. -/
theorem self_equal [DecidableEq A] (v : Deferred X A) (x : X) :
    (equal v v).eval x = true := by simp


/-! Use {name}`known` for constants and {name}`pending` for inputs.
For example {lean}`(known 3 + known 4 : Deferred Bool Nat) = known 7`.
The two operands of {name}`lift₂` share one index, even when both are pending. -/
end Deferred
end BelayFoundations
