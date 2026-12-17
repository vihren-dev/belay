module

import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings

public section

set_option doc.verso true

/-! Characterize the joint choices for a finite set of expression keys. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- On distinct keys, a successful product contains exactly the assignments that select a
listed value at each key and the fallback elsewhere. Induct on the keys. Removing the first
override recovers an assignment for the tail. -/
theorem mem_choicesAt {κ α : Type} [DecidableEq κ] (fallback : κ → α)
    (options : κ → Option (List α)) (keys : List κ) (fuel : Nat)
    {fs : List (κ → α)} (listed : choicesAt fallback options keys fuel = some fs)
    (unique : keys.Nodup) (f : κ → α) :
    f ∈ fs ↔ (∀ k ∈ keys, ∃ vs, options k = some vs ∧ f k ∈ vs) ∧
        ∀ k ∉ keys, f k = fallback k := by
  induction keys generalizing fs fuel f with
  | nil =>
    simp only [choicesAt] at listed
    split at listed <;> cases listed
    simp [funext_iff]
  | cons k ks ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    unfold choicesAt at listed
    obtain ⟨vs, hv, listed⟩ := Option.bind_eq_some_iff.mp listed
    obtain ⟨_, _, listed⟩ := Option.bind_eq_some_iff.mp listed
    obtain ⟨rest, hr, eq⟩ := Option.bind_eq_some_iff.mp listed
    cases eq
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨v, h, mem⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
      obtain ⟨allowed, default_⟩ := (ih _ hr unique _).mp hg
      constructor
      · intro key member
        rcases List.mem_cons.mp member with rfl | inside
        · exact ⟨vs, hv, by simpa using h⟩
        · have ne : key ≠ k := fun eq => fresh (eq ▸ inside)
          simpa [ne] using allowed key inside
      · intro key missing
        simp only [List.mem_cons, not_or] at missing
        simp [missing.1, default_ key missing.2]
    · rintro ⟨allowed, default_⟩
      let g := fun key => if key = k then fallback k else f key
      have chosen := allowed k List.mem_cons_self
      simp only [hv, Option.some.injEq, exists_eq_left'] at chosen
      refine ⟨f k, chosen, List.mem_map.mpr ⟨g, (ih _ hr unique g).mpr ⟨?_, ?_⟩, ?_⟩⟩
      · intro key inside
        have ne : key ≠ k := fun eq => fresh (eq ▸ inside)
        simpa [g,ne] using allowed key (List.mem_cons_of_mem _ inside)
      · intro key miss
        by_cases eq : key = k
        · simp [g, eq]
        · simpa [g, eq] using default_ key (by simp [eq, miss])
      · funext key
        by_cases eq : key = k <;> simp [eq, g]

/-- Suppose the product succeeds on distinct keys in the domain. At each key, every
successful option list contains exactly the allowed values. The fallback is allowed
throughout the domain. Suppose agreement on these keys preserves a property. Then some
listed assignment has that property exactly when some assignment allowed throughout the
domain has it. Keep the choices on the observed keys and extend the rest with the fallback. -/
theorem on_keys_iff {κ α : Type} [DecidableEq κ] (keys : List κ)
    (fallback : κ → α) (options : κ → Option (List α)) (allowed : κ → α → Prop)
    (domain : κ → Prop) (ready : ∀ k ∈ keys, domain k)
    (default_ : ∀ k, domain k → allowed k (fallback k))
    (exact_ : ∀ k ∈ keys, ∀ vs, options k = some vs → ∀ v, v ∈ vs ↔ allowed k v)
    (fuel : Nat) {fs : List (κ → α)} (listed : choicesAt fallback options keys fuel = some fs)
    (unique : keys.Nodup) (P : (κ → α) → Prop)
    (stable : ∀ f g, (∀ k ∈ keys, f k = g k) → P f → P g) :
    (∃ f ∈ fs, P f) ↔ ∃ g, (∀ k, domain k → allowed k (g k)) ∧ P g := by
  have available : ∀ k ∈ keys, ∃ vs, options k = some vs := by
    clear P stable exact_ ready default_ unique
    induction keys generalizing fs fuel with
    | nil => simp
    | cons k ks ih =>
      unfold choicesAt at listed
      obtain ⟨vs, hv, listed⟩ := Option.bind_eq_some_iff.mp listed
      obtain ⟨_, _, listed⟩ := Option.bind_eq_some_iff.mp listed
      obtain ⟨_, hr, _⟩ := Option.bind_eq_some_iff.mp listed
      intro key hk
      rcases List.mem_cons.mp hk with rfl | inside
      · exact ⟨vs, hv⟩
      · exact ih _ hr _ inside
  constructor
  · rintro ⟨f, member, h⟩
    obtain ⟨ok, off⟩ := (mem_choicesAt _ _ _ _ listed unique f).mp member
    refine ⟨f, fun k dom => ?_, h⟩
    by_cases hk : k ∈ keys
    · obtain ⟨vs, hv, member⟩ := ok k hk
      exact (exact_ k hk vs hv _).mp member
    · rw [off k hk]
      exact default_ k dom
  · rintro ⟨g, ok, h⟩
    let f := fun k => if k ∈ keys then g k else fallback k
    refine ⟨f, (mem_choicesAt _ _ _ _ listed unique f).mpr ⟨?_, ?_⟩, ?_⟩
    · intro k hk
      obtain ⟨vs, hv⟩ := available k hk
      exact ⟨vs, hv, (exact_ k hk vs hv _).mpr (by simpa [f,hk] using ok k (ready k hk))⟩
    · intro k hk
      simp [f,hk]
    · exact stable g f (fun k hk => by simp [f,hk]) h

end Belay.Sqlite.Model.Resolved
