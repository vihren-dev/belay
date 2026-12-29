import BelayRelational.Finite.Laws

set_option doc.verso true

/-! Consumer examples and counterexamples for the Finite contract. -/
namespace FiniteClient
open Belay.Relational BelayFoundations

/-- A key space may be inhabited while the payload type is empty. -/
example : (Family.empty : Family Nat Empty).rows = [] := rfl

/-- A present missing value differs from a missing occurrence. -/
example : (Family.ofList [(none : Option Nat)]).lookup? 0 = some none ∧
    (Family.ofList [(none : Option Nat)]).lookup? 1 = none := by decide

/-- Projection collisions preserve two distinct original keys. -/
example : ((Family.ofList [4,5]).project fun _ => 0).domain.ids = [0,1] := by decide

/-- Reusing the same key on each side does not merge occurrences. -/
example : ((Family.single 7 "a").unionAll (Family.single 7 "a")).domain.ids =
    [.inl 7,.inr 7] := by decide

/-- Children of different sizes use positions local to their own parent. -/
def nested := (Family.ofList [[7,7],[],[7]]).bind Family.ofList

/-- Expansion keeps duplicate payloads. -/
example : nested.rows = [7,7,7] := by decide
/-- Expansion keeps the parent and child positions of each duplicate. -/
example : nested.domain.ids = [⟨0,0⟩,⟨0,1⟩,⟨2,0⟩] := by decide

/-- An empty second group leaves the last parent's ID unchanged. -/
example : (nested.restrict fun o => o.key.1 == 2).domain.ids = [⟨2,0⟩] := by decide

/-- Child ID types can depend on parent identity even for identical payloads. -/
def varying := (Family.ofList [7,7]).extend (K := fun i => Fin (i+1))
  fun i a => Family.tabulate ⟨List.finRange (i+1),List.nodup_finRange _⟩ fun _ _ => a

/-- A parent-specific domain can emit a different number of rows per parent. -/
example : varying.rows = [7,7,7] := by decide

/-- Re-keying after selection loses the original identity despite equal rows. -/
example : let r := (Family.ofList [8,7]).select (· == 7)
          r.rows = (Family.ofList r.rows).rows ∧ r.domain.ids ≠ (Family.ofList r.rows).domain.ids :=
  by decide

/-- A consumer can derive an exact list join without allocating identity paths. -/
theorem join_rows {I J A B : Type} (r : Family I A) (s : Family J B) (p : A → B → Bool) :
    (r.bind fun a => (s.select (p a)).project (Prod.mk a)).rows =
      r.rows.flatMap fun a => (s.rows.filter (p a)).map (Prod.mk a) := by simp

end FiniteClient
