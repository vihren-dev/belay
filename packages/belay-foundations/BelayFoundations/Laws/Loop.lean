import BelayFoundations.Laws.App

set_option doc.verso true

namespace BelayFoundations

/-! A trace of public step contracts for Lean's standard list traversal. -/
namespace Application
open Exec Application.Laws
variable {I : Interface} {S E X Y A B M : Type}

/-- Relate each item and reply to their entry and exit state and name supply. -/
abbrev Step (X Y S : Type) := X → S → Nat → Y → S → Nat → Prop

/-- Each prefix has an intermediate state shared with the following suffix. -/
inductive Trace (R : Step X Y S) :
    List X → S → Nat → List Y → S → Nat → Prop where
  /-- Empty traversals preserve the state and supply. -/
  | nil : Trace R [] s n [] s n
  /-- The next step starts at the state and supply produced by its predecessor. -/
  | cons : R x s n y t m → Trace R xs t m ys u k →
      Trace R (x :: xs) s n (y :: ys) u k

/-- For every item, state and supply the handler succeeds and the reply and both successors satisfy the step relation. Rejection can itself be a successful reply. -/
def Implements (w : World I) (f : X → App I S E Y) (R : Step X Y S) :=
  ∀ x s n, ∃ y t m, observe w (f x) s n = .success y t m ∧ R x s n y t m

/-- For any list, state and supply, if every step implements its contract then traversal succeeds with replies and successors forming a trace. Induct on the list and join each step to the suffix at the intermediate state and supply. -/
theorem mapM_trace {w : World I} {f : X → App I S E Y} {R : Step X Y S}
    (body : Implements w f R) (xs : List X) (s : S) (n : Nat) :
    ∃ ys u k, observe w (xs.mapM f) s n = .success ys u k ∧ Trace R xs s n ys u k := by
  induction xs generalizing s n with
  | nil => exact ⟨[], s, n, by rw [List.mapM_nil, obs_pure], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, t, m, hy, step⟩ := body x s n
    obtain ⟨ys, u, k, hs, rest⟩ := ih t m
    refine ⟨y :: ys, u, k, ?_, .cons step rest⟩
    rw [List.mapM_cons, obs_bind, hy, Reply.nextStep, obs_bind, hs, Reply.nextStep, obs_pure]

namespace Trace
variable {R : Step X Y S} {xs : List X} {ys : List Y} {s u : S} {n k : Nat}

/-- Every trace has equally many requests and replies. Each step adds one of each. -/
theorem length (h : Trace R xs s n ys u k) : ys.length = xs.length := by
  induction h <;> simp_all

/-- Every trace starting from an invariant and preserving it at each related step ends with that invariant. Induct over the trace. -/
theorem preserves (h : Trace R xs s n ys u k) (P : S → Nat → Prop)
    (step : ∀ x a i y b j, R x a i y b j → P a i → P b j)
    (start : P s n) : P u k := by
  induction h with
  | nil => exact start
  | cons r _ ih => exact ih (step _ _ _ _ _ _ r start)

/-- If every related step advances the supply by a fixed amount, each trace increases its initial supply by the length times that amount. Induct over the trace and add one step. -/
theorem advances (h : Trace R xs s n ys u k) (d : Nat)
    (step : ∀ x a i y b j, R x a i y b j → j = i + d) : k = n + xs.length * d := by
  induction h with
  | nil => simp
  | cons r _ ih =>
    rw [ih, step _ _ _ _ _ _ r, List.length_cons, Nat.succ_mul]
    omega
end Trace

namespace Laws

/-- For every world, initial state, supply, program and function, mapping the
function over the program applies it to a successful value and preserves
the successor state and supply. Failures and gaps propagate unchanged.
Rewrite the map as a bind followed by a pure return and apply {name}`obs_bind`. -/
theorem obs_map (w : World I) (s : S) (n : Nat)
    (p : App I S E A) (f : A → B) :
    observe w (f <$> p) s n =
      (observe w p s n).nextStep (fun a t m => .success (f a) t m) := by
  rw [← bind_pure_comp, obs_bind]
  rfl

attribute [scoped simp] obs_map
end Laws

/-- Run a deterministic reference step on each input in order. Thread the
reference state and identity supply through the steps and return all replies
in order together with the final state and supply. -/
def simulate (step : X → M → Nat → Y × M × Nat) :
    List X → M → Nat → List Y × M × Nat
  | [], m, n => ([],m,n)
  | x :: xs, m, n =>
    let first := step x m n
    let rest := simulate step xs first.2.1 first.2.2
    (first.1 :: rest.1, rest.2)

/-- Suppose every step from related states succeeds, matching the reference reply and supply and relating the successors. Then from any related starts, every list traversal succeeds with the simulated replies and supply and a related final state. No behavior is required outside the relation. Induct on the list carrying the relation through each step. -/
theorem mapM_simulation {w : World I} {f : X → App I S E Y}
    {holds : S → M → Prop} {step : X → M → Nat → Y × M × Nat}
    (body : ∀ x s m n, holds s m →
      ∃ t, observe w (f x) s n = .success (step x m n).1 t (step x m n).2.2 ∧
        holds t (step x m n).2.1)
    (xs : List X) (s : S) (m : M) (n : Nat) (h : holds s m) :
    ∃ t, observe w (xs.mapM f) s n =
      .success (simulate step xs m n).1 t (simulate step xs m n).2.2 ∧
      holds t (simulate step xs m n).2.1 := by
  induction xs generalizing s m n with
  | nil => exact ⟨s, by rw [List.mapM_nil, obs_pure]; rfl, h⟩
  | cons x xs ih =>
    obtain ⟨t,cmd,ht⟩ := body x s m n h
    obtain ⟨u,tail,hu⟩ := ih t _ (step x m n).2.2 ht
    refine ⟨u, ?_, hu⟩
    rw [List.mapM_cons, obs_bind, cmd, Reply.nextStep, obs_bind, tail, Reply.nextStep, obs_pure]
    rfl

/-- Check one iteration. Yield requires the invariant on the remaining list.
Break requires the postcondition immediately. A failure or gap requires the
postcondition on that same outcome, with no obligations on later elements. -/
def LoopStep (inv : List X → A → S → Nat → Prop) (post : Reply S E A → Prop)
    (tail : List X) : Reply S E (ForInStep A) → Prop
  | .success (.yield a) s n => inv tail a s n
  | .success (.done a) s n => post (.success a s n)
  | .failure e s n => post (.failure e s n)
  | .gap why => post (.gap why)

/-- For any list loop, if the invariant holds initially, implies the postcondition
at exhaustion and each body satisfies {name}`LoopStep` from the invariant, then
the full observation satisfies the postcondition. Induct on the remaining list.
Only a yield uses the induction hypothesis. For an inner loop, choose the outer
{name}`LoopStep` as its postcondition. -/
theorem forIn_rule {w : World I} {f : X → A → App I S E (ForInStep A)}
    {xs : List X} {a : A} {s : S} {n : Nat} {post : Reply S E A → Prop}
    (inv : List X → A → S → Nat → Prop)
    (initial : inv xs a s n)
    (exhausted : ∀ b t m, inv [] b t m → post (.success b t m))
    (step : ∀ x tail b t m, inv (x :: tail) b t m →
      LoopStep inv post tail (observe w (f x b) t m)) :
    post (observe w (forIn xs a f) s n) := by
  induction xs generalizing a s n with
  | nil => rw [List.forIn_nil, obs_pure]; exact exhausted _ _ _ initial
  | cons x tail ih =>
    have next := step x tail a s n initial
    rw [List.forIn_cons, obs_bind]
    cases h : observe w (f x a) s n <;> rw [h] at next
    · rename_i result t m
      cases result with
      | done b => exact next
      | yield b => exact ih next
    · exact next
    · exact next

end Application
end BelayFoundations
