import Belay.Sqlite.Model.Bags.Distinct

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
def IsPick (l p : List α) : Prop :=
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

/-- For all lists {lit}`p` and {lit}`kept`: if no row of {lit}`kept ++ p` is the same as a later row,
then the fold of {name}`keepFirst` over {lit}`p` from {lit}`kept` keeps each row: it is
{lit}`kept ++ p`.
Proof sketch: induction on {lit}`p`. No kept row is the same as the next row, so each step keeps
it. -/
theorem foldl_keepFirst_of_pairwise : ∀ (p kept : List α),
    (kept ++ p).Pairwise (fun a b => same a b = false) → p.foldl (keepFirst same) kept = kept ++ p
  | [], kept, _ => by simp
  | x :: p, kept, pw => by
    have fresh : kept.any (same · x) = false := List.any_eq_false.mpr fun a ha => by
      simp [(List.pairwise_append.mp pw).2.2 a ha x (List.mem_cons_self ..)]
    have keeps : keepFirst same kept x = kept ++ [x] := by simp [keepFirst, fresh]
    rw [List.foldl_cons, keeps, foldl_keepFirst_of_pairwise p _ (by simpa using pw)]
    simp

/-- For all lists {lit}`rest` and {lit}`kept`: if for each row {lit}`z` of {lit}`rest` some row {lit}`w` of
{lit}`kept` has {lit}`same w z`, then the fold of {name}`keepFirst` over {lit}`rest` from {lit}`kept` keeps no
row: it is {lit}`kept`.
Proof sketch: induction on {lit}`rest`. A kept row is the same as the next row, so each step skips
it. -/
theorem foldl_keepFirst_of_covered : ∀ (rest kept : List α),
    (∀ z ∈ rest, ∃ w ∈ kept, same w z = true) → rest.foldl (keepFirst same) kept = kept
  | [], _, _ => rfl
  | x :: rest, kept, cov => by
    have skips : keepFirst same kept x = kept := by
      simp [keepFirst, List.any_eq_true.mpr (cov x (List.mem_cons_self ..))]
    rw [List.foldl_cons, skips,
      foldl_keepFirst_of_covered rest kept fun z hz => cov z (List.mem_cons_of_mem _ hz)]

/-- For all lists {lit}`l` and {lit}`p`: if {lit}`p` has no duplicates and each row of {lit}`p` is a row
of {lit}`l`, then {lit}`l` is a permutation of {lit}`p` followed by the other rows.
Proof sketch: induction on {lit}`l`. When the first row {lit}`x` of {lit}`l` is in {lit}`p`, the rest of
{lit}`p` is in the rest of {lit}`l`, and {lit}`x` moves to its place in {lit}`p`. -/
theorem exists_perm_append_of_nodup : ∀ (l p : List α), p.Nodup → (∀ a ∈ p, a ∈ l) →
    ∃ rest, l.Perm (p ++ rest)
  | [], p, _, mem => by
    have empty : p = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by simpa using mem a ha
    exact ⟨[], by simp [empty]⟩
  | x :: l, p, nd, mem => by
    rcases Classical.em (x ∈ p) with hx | hx
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      have nd' := List.nodup_cons.mp (nd.perm List.perm_middle)
      obtain ⟨rest, pr⟩ := exists_perm_append_of_nodup l (s ++ t) nd'.2 fun a ha =>
        (List.mem_cons.mp (mem a (List.mem_append.mpr ((List.mem_append.mp ha).imp id
          (List.mem_cons_of_mem _))))).resolve_left fun e => nd'.1 (e ▸ ha)
      exact ⟨rest, (pr.cons x).trans (by simpa using List.perm_middle.symm.append_right rest)⟩
    · obtain ⟨rest, pr⟩ := exists_perm_append_of_nodup l p nd fun a ha =>
        (List.mem_cons.mp (mem a ha)).resolve_left fun e => hx (e ▸ ha)
      exact ⟨x :: rest, (pr.cons x).trans List.perm_middle.symm⟩

/-- For each list {lit}`l` whose rows are each the same as themselves and each bag {lit}`c`: DISTINCT
under {lit}`same` on the bag of {lit}`l` permits {lit}`c` if and only if {lit}`c` is the bag of a pick
of {lit}`l` ({name}`IsPick`).
Proof sketch: the first row of each class in an arrangement is a pick of the arrangement, so of
{lit}`l` ({name}`foldl_keepFirst_facts`). Conversely, an arrangement that starts with the pick
keeps the pick and nothing else ({name}`foldl_keepFirst_of_pairwise`,
{name}`foldl_keepFirst_of_covered`). -/
theorem distinct_ofList_iff (l : List α) (refl : ∀ x ∈ l, same x x = true) (c : Bag α) :
    (ofList l).distinct same c ↔ ∃ p, IsPick same l p ∧ c = ofList p := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have pm := ofList_eq_iff.mp hm
    obtain ⟨pw, mem, -, cov⟩ := foldl_keepFirst_facts same m []
      (fun x hx => refl x (pm.mem_iff.mp hx)) .nil
    refine ⟨firstOfEach same m, ⟨pw, fun a ha => ?_, fun z hz => cov z (pm.mem_iff.mpr hz)⟩, rfl⟩
    exact pm.mem_iff.mp ((mem a ha).resolve_left List.not_mem_nil)
  · rintro ⟨p, ⟨pw, mem, cov⟩, rfl⟩
    have nd : p.Nodup := pw.imp_of_mem fun ha _ h e => by
      subst e; simp [refl _ (mem _ ha)] at h
    obtain ⟨rest, pr⟩ := exists_perm_append_of_nodup l p nd mem
    refine ⟨p ++ rest, ofList_eq_iff.mpr pr.symm, ?_⟩
    show ofList p = ofList (firstOfEach same (p ++ rest))
    unfold firstOfEach
    rw [List.foldl_append, foldl_keepFirst_of_pairwise same p [] (by simpa using pw),
      List.nil_append, foldl_keepFirst_of_covered same rest p fun z hz =>
        cov z (pr.mem_iff.mpr (List.mem_append_right p hz))]

end Bag

end Belay.Sqlite.Model.Bags
