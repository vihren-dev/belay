module

import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep

public section

set_option doc.verso true

/-! A selected derivation can combine finite sets of required reads. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Some finite list of keys suffices for the property. Each comparison that agrees at
all those keys satisfies the property. For a constant truth, use the empty list. -/
def FiniteDemand {κ ι : Type} (agree : κ → ι → Prop) (property : ι → Prop) : Prop :=
  ∃ keys : List κ, ∀ i, (∀ k ∈ keys, agree k i) → property i

namespace FiniteDemand
variable {κ ι α β : Type} {agree : κ → ι → Prop}

/-- A property that holds at every comparison needs no keys. -/
theorem always {P : ι → Prop} (p : ∀ i, P i) : FiniteDemand agree P :=
  ⟨[], fun i _ => p i⟩

/-- A pointwise consequence uses the same keys as its premise. -/
theorem imp {P Q : ι → Prop} (p : FiniteDemand agree P) (h : ∀ i, P i → Q i) :
    FiniteDemand agree Q := by
  obtain ⟨ks, good⟩ := p
  exact ⟨ks, fun i ha => h i (good i ha)⟩

/-- Two properties hold together on the concatenation of their finite lists of keys. -/
theorem both {P Q : ι → Prop} (p : FiniteDemand agree P) (q : FiniteDemand agree Q) :
    FiniteDemand agree fun i => P i ∧ Q i := by
  obtain ⟨xs, px⟩ := p
  obtain ⟨ys, qy⟩ := q
  exact ⟨xs ++ ys, fun i h => ⟨px i fun k hk => h k (List.mem_append_left _ hk),
    qy i fun k hk => h k (List.mem_append_right _ hk)⟩⟩

/-- Agreement at a single key needs just that key. -/
theorem key (k : κ) : FiniteDemand agree (agree k) :=
  ⟨[k], fun _ h => h k (List.mem_singleton_self _)⟩

/-- All members of a finite list can impose their own demand. Induct on the list and
concatenate the keys of the head and tail. The empty list requires nothing. -/
theorem all (xs : List α) {P : α → ι → Prop}
    (each : ∀ x ∈ xs, FiniteDemand agree (P x)) :
    FiniteDemand agree fun i => ∀ x ∈ xs, P x i := by
  induction xs with
  | nil => exact always (by simp)
  | cons x xs ih =>
    apply ((each x (by simp)).both (ih fun y hy => each y (by simp [hy]))).imp
    intro i h
    simpa using h

/-- All the choices in a permitted list selection use a finite union of demands.
Take the witnesses from each bind in order. -/
theorem select (xs : List α) {f : α → ND β} {g : ι → α → ND β}
    (each : ∀ x ∈ xs, ∀ y, f x y → FiniteDemand agree fun i => g i x y)
    {ys : List β} (sel : (xs.mapM f : ND _) ys) :
    FiniteDemand agree fun i => (xs.mapM (g i) : ND _) ys := by
  induction xs generalizing ys with
  | nil => exact always fun _ => sel
  | cons x xs ih =>
    obtain ⟨y, tail, rfl, head, rest⟩ := (select_cons_iff ..).mp sel
    apply ((each x (by simp) y head).both (ih (fun z hz => each z (by simp [hz])) rest)).imp
    exact fun _ h => (select_cons_iff ..).mpr ⟨_, _, rfl, h.1, h.2⟩

/-- A permitted bag traversal uses the finite demands of one selected list of members.
Choose the lists in the definition and apply the list selection law. -/
theorem traverse (b : Bag α) {f : α → ND β} {g : ι → α → ND β}
    (each : ∀ x ∈ b, ∀ y, f x y → FiniteDemand agree fun i => g i x y)
    {out : Bag β} (sel : b.traverse f out) :
    FiniteDemand agree fun i => b.traverse (g i) out := by
  obtain ⟨xs, rfl⟩ := Bag.exists_ofList b
  rw [Bag.traverse_ofList] at sel
  obtain ⟨ys, selected, rfl⟩ := sel
  apply (select xs (fun x mem => each x mem) selected).imp
  exact fun _ h => Bag.traverse_sample _ h

/-- The result of a fold is preserved if every step at fixed inputs can be preserved.
The accumulator may depend on earlier reads. Keep those reads before the next step. -/
theorem fold {f : β → α → β} {g : ι → β → α → β}
    (step : ∀ b x, FiniteDemand agree fun i => f b x = g i b x) (xs : List α) (init : β) :
    FiniteDemand agree fun i => xs.foldl f init = xs.foldl (g i) init := by
  induction xs generalizing init with
  | nil => exact always fun _ => rfl
  | cons x xs ih =>
    apply ((step init x).both (ih (f init x))).imp
    intro i h
    simpa only [List.foldl_cons, ← h.1] using h.2

/-- All members of a bag impose only finitely many demands. Take any list whose bag
equals the given bag and use the finite-list law. -/
theorem bag (b : Bag α) {P : α → ι → Prop} (each : ∀ x ∈ b, FiniteDemand agree (P x)) :
    FiniteDemand agree fun i => ∀ x ∈ b, P x i := by
  obtain ⟨xs, rfl⟩ := Bag.exists_ofList b
  exact all xs each

end FiniteDemand
end Belay.Sqlite.Model.Resolved
