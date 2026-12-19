module

import Belay.Sqlite.Model.Bags.BagLaws
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep

public section

set_option doc.verso true

/-! A list of independent readers can store its choices under distinct keys. -/

namespace Belay.Sqlite.Model.Bags.ND

/-- Let the keys of a list be distinct. If a valid choice at each item realizes exactly its
permitted values, a list is permitted exactly when one choice per key realizes it. Validity
is required only for keys in the list. Proof sketch: extend the choices for the tail with the
choice for the head. -/
theorem mapM_iff_choices {α β κ γ : Type} [Inhabited γ] {f : α → ND β} (key : α → κ)
    (valid : α → γ → Prop) (run : α → γ → β)
    (exactAt : ∀ a b, f a b ↔ ∃ c, valid a c ∧ b = run a c)
    {items : List α} (distinct : (items.map key).Nodup) (values : List β) :
    items.mapM f values ↔ ∃ pick : κ → γ, (∀ a ∈ items, valid a (pick (key a))) ∧
      values = items.map fun a => run a (pick (key a)) := by
  classical
  induction items generalizing values with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    simp only [List.mapM_cons, ND.bind_apply, ND.pure_apply, ih tail, exactAt]
    constructor
    · rintro ⟨_, ⟨head, ok, rfl⟩, _, ⟨pick, good, rfl⟩, rfl⟩
      let g k := if k = key a then head else pick k
      have atHead : g (key a) = head := by simp [g]
      have later (x) (mem : x ∈ xs) : g (key x) = pick (key x) := by
        have different : key x ≠ key a := fun e => fresh (e ▸ List.mem_map_of_mem mem)
        simp [g, different]
      refine ⟨g, ?_, ?_⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | m
        · rwa [atHead]
        · rw [later x m]; exact good x m
      · simp only [List.map_cons, atHead, List.cons.injEq, true_and]
        exact List.map_congr_left fun x mem => congrArg (run x) (later x mem).symm
    · rintro ⟨pick, good, rfl⟩
      exact ⟨_, ⟨_, good a (.head _), rfl⟩, _, ⟨pick, fun x m => good x (.tail _ m), rfl⟩, rfl⟩

end Belay.Sqlite.Model.Bags.ND
