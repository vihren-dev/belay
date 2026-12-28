import BelayFoundations.Laws.Loop
import BelayFoundations.Laws.Local

set_option doc.verso true

/-! A7a. Check dependent queries, partial simulation, early exits and
separation using the public observation equations. -/
namespace Regression
open BelayFoundations Exec Application
open scoped Application.Laws

/-- Exercise a dependent family and concrete reply types. -/
abbrev Mixed : Interface := ⟨Bool, fun b => if b then Nat else Bool⟩

example (w : World Mixed) :
    run w (Program.query (I := Mixed) true : Program Mixed Nat) = .value (w true) := by
  simp only [run_query]

example (w : World Mixed) :
    run w (Program.query (I := Mixed) false : Program Mixed Bool) = .value (w false) := by
  simp

/-- A command whose model is defined only inside the invariant. -/
def partialStep (b : Bool) : App Mixed Bool Unit Bool := do
  if ← get then pure b else force (.gap "invalid state")

/-- The reference machine echoes inputs with unchanged supply. -/
def specification (b : Bool) (_ : Unit) (n : Nat) := (b,(),n)

/-- Every traversal starting in the valid state matches the reference machine and remains valid. The simulation requires nothing of invalid states. -/
theorem restricted (w : World Mixed) (xs : List Bool) (n : Nat) :
    ∃ t, observe w (xs.mapM partialStep) true n =
      .success (simulate specification xs () n).1 t (simulate specification xs () n).2.2 ∧
      t = true := by
  apply mapM_simulation (holds := fun a _ => a = true) (step := specification)
  · intro x s m i h
    subst s
    exact ⟨true,rfl,rfl⟩
  · rfl

example (w : World Mixed) :
    observe w (partialStep false) false 0 = .gap "invalid state" := rfl

/-- Stop at the first positive input before a later gap can be reached. -/
def untilPositive (x : Nat) (a : Nat) : App Mixed Bool Unit (ForInStep Nat) :=
  if x = 0 then pure (.yield a) else pure (.done x)

/-- A positive head exits before any suffix can change the result. -/
example (w : World Mixed) (xs : List Nat) (n : Nat) :
    observe w (forIn (1 :: xs) 0 untilPositive) true n = .success 1 true n := by
  rw [List.forIn_cons, obs_bind]
  simp [untilPositive]

/-- Every list terminates with the initial state and supply. The proof
must cover exhaustion as well as an arbitrary early break. -/
example (w : World Mixed) (xs : List Nat) (n : Nat) :
    (fun r => ∃ a, r = Reply.success a true n)
      (observe w (forIn xs 0 untilPositive) true n) := by
  apply forIn_rule (post := fun r => ∃ a, r = Reply.success a true n) (fun _ _ t m => t = true ∧ m = n)
  · exact ⟨rfl,rfl⟩
  · rintro b t m ⟨rfl,rfl⟩
    exact ⟨_,rfl⟩
  · rintro x tail b t m ⟨rfl,rfl⟩
    by_cases h : x = 0 <;> simp [untilPositive, h, LoopStep]

/-- The two accounts sit under a shared parent in a nested map. -/
abbrev Ledger := Bool → Bool → Nat

/-- Focus on one account within the first branch. -/
def account (i : Bool) : Lens Ledger Nat := (Lens.atKey false).comp (Lens.atKey i)

/-- Any action on one account preserves the other on success or error.
A gap carries no obligation. -/
example (p : App Mixed Nat Unit Nat) (w : World Mixed) (s : Ledger) (n : Nat) :
    (observe w (zoom (account false) p) s n).Preserves (account true).read s := by
  apply zoom_frame
  exact ((Lens.separate_keys (A := Nat) (by decide : false ≠ true)).inside
    (Lens.atKey false)).1

/-- The same argument would be false with aliased accounts. -/
example : ¬ (account false).Separated (account false) := by
  intro h
  have bad : 1 = (0 : Nat) := h.1 (fun _ _ => 0) 1
  contradiction

end Regression
