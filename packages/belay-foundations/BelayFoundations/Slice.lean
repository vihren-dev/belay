import BelayFoundations.Core

set_option doc.verso true

/-! Run a potentially endless computation in slices of finite steps. The
budget counts calls to the step function. Include all state needed to resume
in the checkpoint, including any question identities that the next step
must reuse. -/
namespace BelayFoundations.Slice
open BelayFoundations.Exec
variable {I : Interface} {S A : Type}

/-- Run one finite part of a computation from a checkpoint. Return a result
with {name}`Sum.inl` or yield a new checkpoint with {name}`Sum.inr`. -/
abbrev Step (I : Interface) (S A : Type) := S → Program I (A ⊕ S)

/-- Run at most the given number of steps. A zero budget returns the
current checkpoint. For example, a budget of one runs the first step and
returns either its result or its successor checkpoint. -/
def take (step : Step I S A) : Nat → S → Program I (A ⊕ S)
  | 0, s => .ret (.inr s)
  | n+1, s => (step s).bind fun
    | .inl a => .ret (.inl a)
    | .inr t => take step n t

/-- Continue a checkpoint with the given budget. If the preceding slice
returned a result, keep that result. -/
def resume (step : Step I S A) (n : Nat) : A ⊕ S → Program I (A ⊕ S)
  | .inl a => .ret (.inl a)
  | .inr t => take step n t

/-- For every step function, pair of budgets, and starting state, taking
the sum of the budgets gives the same program as taking the first budget
and then using {name}`resume` with the second. This equality preserves all
questions, gaps, and returns, including checkpoints.
Induct on the first budget. After a step, use the induction hypothesis
at the successor checkpoint, or return the result directly. -/
theorem split (step : Step I S A) (n m : Nat) (s : S) :
    take step (n+m) s = (take step n s).bind (resume step m) := by
  induction n generalizing s with
  | zero => simp [take, Program.bind, resume]
  | succ n ih =>
    rw [Nat.succ_add, take, take, Program.bind_assoc]
    congr 1
    funext reply
    cases reply with
    | inl a => rfl
    | inr t => exact ih t

end BelayFoundations.Slice
