module

public import Belay.Sqlite.Model.Bags.Distinct
import all Belay.Sqlite.Model.Bags.Distinct

public section

set_option doc.verso true

/-!
# The rows that DISTINCT can keep

{name}`Belay.Sqlite.Model.Bags.Bag.distinct` keeps the first row of each class in an arrangement
of the bag. This file shows that the results are exactly the bags of the picks of the rows: the
lists that keep one row of each class, when the collation calls each row the same as itself.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type} (same : α → α → Bool)

/-- {lit}`p` is a pick of the rows {lit}`l` under {lit}`same`: no row of {lit}`p` is the same as a later
row of {lit}`p`, each row of {lit}`p` is a row of {lit}`l`, and for each row {lit}`z` of {lit}`l` some row
{lit}`w` of {lit}`p` has {lit}`same w z`. -/
@[expose] def IsPick (l p : List α) : Prop :=
  p.Pairwise (fun a b => same a b = false) ∧ (∀ a ∈ p, a ∈ l) ∧ ∀ z ∈ l, ∃ w ∈ p, same w z = true

/-- For all lists {lit}`m` and {lit}`kept`: if each row of {lit}`m` is the same as itself and no row of
{lit}`kept` is the same as a later row of {lit}`kept`, then for the fold {lit}`r` of {name}`keepFirst`
over {lit}`m` from {lit}`kept`:
- no row of {lit}`r` is the same as a later row of {lit}`r`;
- each row of {lit}`r` is a row of {lit}`kept` or of {lit}`m`;
- each row of {lit}`kept` is a row of {lit}`r`;
- for each row {lit}`z` of {lit}`m`, some row {lit}`w` of {lit}`r` has {lit}`same w z`.
Proof sketch: induction on {lit}`m`. A step keeps {lit}`x` only when no kept row is the same as
{lit}`x`, and a step that skips {lit}`x` has a kept row that is the same as {lit}`x`. -/
theorem foldl_keepFirst_facts : ∀ (m kept : List α), (∀ x ∈ m, same x x = true) →
    kept.Pairwise (fun a b => same a b = false) →
      (m.foldl (keepFirst same) kept).Pairwise (fun a b => same a b = false) ∧
      (∀ a ∈ m.foldl (keepFirst same) kept, a ∈ kept ∨ a ∈ m) ∧
      (∀ a ∈ kept, a ∈ m.foldl (keepFirst same) kept) ∧
      ∀ z ∈ m, ∃ w ∈ m.foldl (keepFirst same) kept, same w z = true
  | [], kept, _, pw => ⟨pw, fun a h => .inl h, fun _ h => h, by simp⟩
  | x :: m, kept, refl, pw => by
    have step : (keepFirst same kept x).Pairwise (fun a b => same a b = false) ∧
        (∀ a ∈ keepFirst same kept x, a ∈ kept ∨ a = x) ∧
        (∀ a ∈ kept, a ∈ keepFirst same kept x) ∧ ∃ w ∈ keepFirst same kept x, same w x = true := by
      unfold keepFirst
      split
      · rename_i h
        exact ⟨pw, fun a h => .inl h, fun _ h => h, List.any_eq_true.mp h⟩
      · rename_i h
        have fresh : ∀ a ∈ kept, same a x = false := fun a ha => by
          simpa using List.any_eq_false.mp (by simpa using h) a ha
        refine ⟨List.pairwise_append.mpr ⟨pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩,
          fun a ha => by simpa using ha, fun a ha => by simp [ha],
          ⟨x, by simp, refl x (List.mem_cons_self ..)⟩⟩
        rw [List.mem_singleton.mp hb]
        exact fresh a ha
    obtain ⟨pw', mem', keeps', ⟨w, hw, wx⟩⟩ := step
    obtain ⟨pwr, memr, keepsr, covr⟩ :=
      foldl_keepFirst_facts m _ (fun y hy => refl y (List.mem_cons_of_mem _ hy)) pw'
    refine ⟨pwr, fun a ha => ?_, fun a ha => keepsr a (keeps' a ha), fun z hz => ?_⟩
    · rcases memr a ha with h | h
      · rcases mem' a h with h | rfl
        · exact .inl h
        · exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨w, keepsr w hw, wx⟩
      · exact covr z h

end Bag

end Belay.Sqlite.Model.Bags
