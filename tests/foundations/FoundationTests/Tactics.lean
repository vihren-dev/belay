import BelayFoundations.Automation

set_option doc.verso true

namespace AdapterChecks
open BelayFoundations Exec Application
open scoped Application Application.Laws

/-! A7b. Check that {tactic}`verify batch maintaining inv ensuring post`
keeps nested loop labels stable and that {tactic}`checkSteps` and
{tactic}`explainGoals` leave manual proofs possible. -/

/-- A fixed interface isolates control flow from search. -/
abbrev Coin : Interface := ⟨Unit, fun _ => Bool⟩

/-- The inner break can also signal an exit from the enclosing loop. -/
def inner (x : Nat) (a : ForInStep Nat) : App Coin Nat Unit (ForInStep (ForInStep Nat)) :=
  if x = 0 then pure (.yield a) else pure (.done (.done x))

/-- Each iteration runs a nested loop, stopping on nonzero items. -/
def outer (x a : Nat) : App Coin Nat Unit (ForInStep Nat) :=
  forIn [x] (.yield a) inner

/-- On a successful reply, both the balance and supply are zero.
Errors and gaps fail this postcondition. -/
def unchanged : Reply Nat Unit Nat → Prop
  | .success _ s n => s = 0 ∧ n = 0
  | .failure _ _ _ => False
  | .gap _ => False

/-- The same invariant works for both accumulator types. -/
def invariant {A : Type} (_ : List Nat) (_ : A) (s n : Nat) := s = 0 ∧ n = 0

/-- The nested loops preserve balance and supply at exhaustion and on early
break. Instantiate the inner postcondition with the outer {name}`LoopStep` obligation. -/
example (w : World Coin) (xs : List Nat) :
    unchanged (observe w (forIn xs 0 outer) 0 0) := by
  verify batch maintaining invariant ensuring unchanged
  case batch.initial => exact ⟨rfl,rfl⟩
  case batch.exhausted => exact fun _ _ _ h => h
  case batch.step =>
    intro input tail acc balance supply valid
    unfold outer
    verify row maintaining invariant ensuring (LoopStep invariant unchanged tail)
    case row.initial => exact valid
    case row.exhausted =>
      intro marker s n h
      cases marker <;> exact h
    case row.step =>
      intro x _ marker s n h
      by_cases zero : x = 0 <;> simp [inner, zero, LoopStep, unchanged] <;> exact h

/-- {tactic}`verify batch maintaining inv ensuring post` must preserve the original
nested labels after local names and binders change. -/
example (w : World Coin) (xs : List Nat) :
    unchanged (observe w (forIn xs 0 outer) 0 0) := by
  let marker := 0
  verify batch maintaining invariant ensuring unchanged
  case batch.initial => exact ⟨rfl,rfl⟩
  case batch.exhausted => exact fun _ _ _ h => h
  case batch.step =>
    intro x rest value s n h
    unfold outer
    verify row maintaining invariant ensuring (LoopStep invariant unchanged rest)
    case row.initial => exact h
    case row.exhausted =>
      intro control _ _ ok
      cases control <;> exact ok
    case row.step =>
      intro y _ control _ _ ok
      by_cases empty : y = marker <;>
        simp [marker] at empty <;> simp [inner, empty, LoopStep, unchanged] <;> exact ok

/-- {tactic}`verify [inner, zero]` uses the supplied branch fact to simplify
a concrete execution without unfolding the transformers. -/
example (w : World Coin) (x : Nat) (zero : x = 0) :
    run w (lower (inner x (.yield 7)) 0) = .value ((.ok (.yield (.yield 7)),0),0) := by
  verify [inner, zero]

#guard_msgs (drop info) in
/-- {tactic}`checkSteps` should synthesize the successful witnesses and leave
the involution proof visible through {tactic}`explainGoals` for manual discharge. -/
example (w : World Coin) (s i : Nat) (f : Nat → Nat) (h : ∀ a, f (f a) = a) :
    ∃ y t j, observe w (set (f (f s)) : App Coin Nat Unit Unit) s i =
      .success y t j ∧ t = s := by
  checkSteps []
  explainGoals
  exact h s

end AdapterChecks
