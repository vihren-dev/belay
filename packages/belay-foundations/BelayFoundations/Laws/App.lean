import BelayFoundations.App
import BelayFoundations.Claim

set_option doc.verso true

namespace BelayFoundations

/-! Equational reasoning for application programs, at one arbitrary world. -/
namespace Application
open Exec

variable {I : Interface} {S E A B : Type}

/-- Any two execution results with equal descriptions are equal. Decode each description back to the original result. -/
theorem describe_injective {x y : End ((Except E A × S) × Nat)}
    (h : describe x = describe y) : x = y := by
  let encode : Reply S E A → End ((Except E A × S) × Nat)
    | .success a s n => .value ((.ok a, s), n)
    | .failure e s n => .value ((.error e, s), n)
    | .gap why => .gap why
  have inv (o : End ((Except E A × S) × Nat)) : encode (describe o) = o := by
    match o with
    | .value ((.ok _, _), _) | .value ((.error _, _), _) | .gap _ => rfl
  exact (inv x).symm.trans ((congrArg encode h).trans (inv y))

/-- Only success reaches the continuation. -/
def Reply.nextStep (k : A → S → Nat → Reply S E B) : Reply S E A → Reply S E B
  | .success a s n => k a s n
  | .failure e s n => .failure e s n
  | .gap why => .gap why

/-- A handler starts with the state and identity supply at the failure. -/
def Reply.handle (k : E → S → Nat → Reply S E A) : Reply S E A → Reply S E A
  | .failure e s n => k e s n
  | .success a s n => .success a s n
  | .gap why => .gap why

/-- Rollback affects the state alone. -/
def Reply.transaction (entry : S) : Reply S E A → Reply S E A
  | .failure e _ n => .failure e entry n
  | .success a s n => .success a s n
  | .gap why => .gap why

variable (w : World I) (s : S) (n : Nat)

/-- For any world and initial state and supply, bind runs the continuation on a successful value and its successors, propagating errors and gaps. Apply the execution bind equation and inspect the first outcome. -/
theorem obs_bind (p : App I S E A) (k : A → App I S E B) :
    observe w (p >>= k) s n =
      (observe w p s n).nextStep (fun a => observe w (k a)) := by
  change describe (run w ((lower p s n).bind _)) = _
  rw [run_bind]
  unfold observe
  generalize run w (lower p s n) = out
  match out with
  | .value ((.ok _, _), _) | .value ((.error _, _), _) | .gap _ => rfl

/-- For any command and handler in a fixed world, a modeled error runs the handler with the state and supply at failure. Success and gaps pass through. Inspect the first outcome after execution bind. -/
theorem obs_catch (p : App I S E A) (k : E → App I S E A) :
    observe w (tryCatch p k) s n =
      (observe w p s n).handle (fun e => observe w (k e)) := by
  change describe (run w ((lower p s n).bind _)) = _
  rw [run_bind]
  unfold observe
  generalize run w (lower p s n) = out
  match out with
  | .value ((.ok _, _), _) | .value ((.error _, _), _) | .gap _ => rfl

/-- Every transaction restores its entry state on failure, preserving the error and successor supply. All successes and gaps pass through unchanged. Inspect the cases of {name}`atomic_run`. -/
theorem obs_atomic (p : App I S E A) :
    observe w (atomic p) s n = (observe w p s n).transaction s := by
  unfold observe
  rw [atomic_run]
  generalize run w (lower p s n) = out
  match out with
  | .value ((.ok _, _), _) | .value ((.error _, _), _) | .gap _ => rfl

/-- Returning a value leaves both state components intact. -/
theorem obs_pure (a : A) :
    observe w (pure a : App I S E A) s n = .success a s n := rfl
/-- An error records the current state before any enclosing rollback. -/
theorem obs_throw (e : E) :
    observe w (throw e : App I S E A) s n = .failure e s n := rfl
/-- A read returns the current application state. -/
theorem obs_get : observe w (get : App I S E S) s n = .success s s n := rfl
/-- Assignment leaves the identity supply untouched. -/
theorem obs_set (t : S) :
    observe w (set t : App I S E Unit) s n = .success () t n := rfl
/-- A pure update applies the supplied state transformation. -/
theorem obs_modify (f : S → S) :
    observe w (modify f : App I S E Unit) s n = .success () (f s) n := rfl
/-- Reservation captures the current identity and advances the supply. -/
theorem obs_reserve (f : Nat → Program I A) :
    observe w (reserve f : App I S E _) s n = .success (f n) s (n+1) := rfl
/-- For every world, state, supply and program builder,
{name}`observe` reports success for {name}`snapshot`. It returns the
program built from the current state and supply, leaves the state
unchanged and advances the supply by one. This follows by definition. -/
theorem obs_snapshot (f : S → Nat → Program I A) :
    observe w (snapshot f : App I S E _) s n = .success (f s n) s (n+1) := rfl

/-- Forcing a saved computation leaves application state untouched. -/
def Reply.fromEnd (s : S) (n : Nat) : End A → Reply S E A
  | .value a => .success a s n
  | .gap why => .gap why

/-- In every world, forcing any saved program propagates its gap or returns its value with the original state and supply. Apply the bind equation to each transformer lift. -/
theorem obs_force (p : Program I A) :
    observe w (force p : App I S E A) s n = Reply.fromEnd s n (run w p) := by
  change describe (run w (((p.bind _).bind _).bind _)) = _
  rw [run_bind, run_bind, run_bind]
  cases run w p <;> rfl

/-- For every world and declared input, reading the input runs that request
in the world. The state and supply are unchanged on success and a gap
propagates. Apply {name}`obs_force` to the input program. -/
theorem obs_receive (id : InputId) (f : InputId → Program I A) :
    observe w (receive id f : App I S E A) s n = Reply.fromEnd s n (run w (f id)) :=
  obs_force w s n (f id)

/-- For every world, program and continuation, running the bound program
runs the continuation in that world on a returned value. A gap propagates
with the same reason. Apply {name}`run_bind` to the monadic bind. -/
theorem run_then (p : Program I A) (f : A → Program I B) :
    run w (p >>= f) = match run w p with
    | .value a => run w (f a)
    | .gap why => .gap why := run_bind w p f

end Application

namespace Application.Laws
open Exec
attribute [scoped simp] obs_bind obs_catch obs_atomic obs_pure obs_throw obs_get obs_set
  obs_modify obs_reserve obs_snapshot obs_force obs_receive run_pure
  run_then run_query Reply.nextStep Reply.handle Reply.transaction Reply.fromEnd

variable {I : Interface} {S E A : Type}

/-- If the observation of a command at a given world, state and supply matches the description of an expected outcome, its exact execution equals that outcome. Apply {name}`describe_injective`. -/
theorem by_observation {w : World I} {p : App I S E A} {s : S} {n : Nat}
    {out : End ((Except E A × S) × Nat)}
    (h : observe w p s n = describe out) : run w (lower p s n) = out :=
  describe_injective h

attribute [scoped simp] describe

/-- For every value, {name}`EarlyReturnT.return` in {name}`App` equals the pure
computation returning that value in the error branch of {name}`Except`.
This inner marker signals an early return to the enclosing handler. -/
theorem early_return {B : Type} (a : A) :
    @EarlyReturnT.return A (App I S E) B _ a =
      (pure (.error a) : App I S E (Except A B)) := rfl

/-- A return exits through the return continuation, bypassing ordinary sequencing. -/
theorem exit_handler {A B C : Type} (a : A) (exit : A → C) (next : B → C) :
    EarlyReturn.runK (.error a) exit next = exit a := rfl

attribute [scoped simp] early_return exit_handler
end Application.Laws

end BelayFoundations
