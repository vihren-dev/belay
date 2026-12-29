import BelayRelational.Order.Laws
import Belay.Sqlite.Model.Bags

set_option doc.verso true

/-! Characterize SQLite DISTINCT with section codes, keeping original IDs visible. -/
namespace RelationalTests.SqliteDistinct
open Belay.Relational Belay.Sqlite.Model.Bags
open BelayFoundations (Occurrence)
variable {I A K : Type} [DecidableEq K] (k : A → K) (r : Family I A)

/-- Compare payload classes without collapsing occurrences of equal rows. -/
def same (x y : Occurrence I A) := decide (k x.value = k y.value)

/-- The section enumerates precisely its witnesses. -/
theorem selected (s : Keys.Section k r) (x : Occurrence I A) :
    x ∈ (Keys.representatives s).rows ↔ ∃ c, (s.pick c).val = x := by
  simp [Keys.representatives,Family.tabulate,Family.rows,Function.comp_def,Keys.Present]

/-- Every section satisfies SQLite's complete {name}`Bag.IsPick` contract.
Proof sketch. The selected rows enumerate distinct labels exactly once.
Their section witnesses show membership and supply a pick for every input. -/
theorem isPick (s : Keys.Section k r) :
    Bag.IsPick (same k) r.occurrences (Keys.representatives s).rows := by
  refine ⟨?_,?_,?_⟩
  · have eq : (Keys.representatives s).rows.map (fun x => k x.value) =
        (Keys.labels k r.rows).ids := by
      have h := fun c => congrArg Subtype.val (s.witness c)
      change ∀ c, k (s.pick c).val.value = c.val at h
      simp [Family.rows,Keys.representatives,Family.tabulate,Function.comp_def]
      refine Eq.trans (List.map_congr_left (g := Subtype.val) ?_) ?_
      exact fun c _ => h c
      exact List.attach_map_subtype_val _
    have nd := eq.symm ▸ (Keys.labels k r.rows).unique
    simpa [List.Nodup,List.pairwise_map,same] using nd
  · intro x hx
    obtain ⟨c,rfl⟩ := (selected k r s x).mp hx
    exact (s.pick c).property
  · intro x hx
    let c := Keys.classify k (r := r) ⟨x,hx⟩
    exact ⟨_,(selected k r s _).mpr ⟨c,rfl⟩,decide_eq_true (congrArg Subtype.val (s.witness c))⟩

/-- Two rows in a pick with equal class labels must be the same occurrence. -/
private theorem unique {xs : List (Occurrence I A)}
    (h : xs.Pairwise (fun a b => same k a b = false)) {a b : Occurrence I A}
    (ha : a ∈ xs) (hb : b ∈ xs) (e : k a.value = k b.value) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨p,t⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | m <;> rcases List.mem_cons.mp hb with rfl | n
    · rfl
    · simpa [same,e] using p _ n
    · simpa [same,e] using p _ m
    · exact ih t m n

/-- Every permitted pick determines a section, up to outer enumeration.
Proof sketch. For each present class, select its unique permitted occurrence.
Both lists have no duplicates and contain the same occurrences. -/
theorem sectionOf {xs : List (Occurrence I A)} (h : Bag.IsPick (same k) r.occurrences xs) :
    ∃ s : Keys.Section k r, xs.Perm (Keys.representatives s).rows := by
  have supply (c : Keys.Present k r) :
      ∃ x ∈ xs, k x.value = c.val := by
    let first := Keys.first k r
    obtain ⟨x,m,e⟩ := h.2.2 _ (first.pick c).property
    exact ⟨x,m,(of_decide_eq_true e).trans (congrArg Subtype.val (first.witness c))⟩
  let f := fun c => Classical.choose (supply c)
  have spec : ∀ c, f c ∈ xs ∧ k (f c).value = c.val := fun c => Classical.choose_spec (supply c)
  let s : Keys.Section k r :=
    ⟨fun c => ⟨f c,h.2.1 _ (spec c).1⟩,fun c => Subtype.ext (spec c).2⟩
  have nodup {ys : List (Occurrence I A)} (w : Bag.IsPick (same k) r.occurrences ys) :
      ys.Nodup := w.1.imp (by intro a b p e; subst b; simp [same] at p)
  refine ⟨s,(List.perm_ext_iff_of_nodup (nodup h) (nodup (isPick k r s))).mpr ?_⟩
  intro x
  rw [selected]
  constructor
  · intro m
    let c := Keys.classify k (r := r) ⟨x,h.2.1 x m⟩
    exact ⟨c,unique k h.1 (spec c).1 m (spec c).2⟩
  · rintro ⟨c,rfl⟩
    exact (spec c).1

/-- One complete result of DISTINCT can be chosen by a single finite table. -/
theorem distinct (b : Bag (Occurrence I A)) :
    (Bag.ofList r.occurrences).distinct (same k) b ↔
      ∃ codes, b = Bag.ofList (Keys.representatives (Keys.chooseMod k r codes)).rows := by
  rw [Bag.distinct_ofList_iff _ _ (by simp [same])]
  constructor
  · rintro ⟨xs,h,rfl⟩
    obtain ⟨s,p⟩ := sectionOf k r h
    obtain ⟨codes,rfl⟩ := Keys.choose_complete k r s
    exact ⟨codes,Bag.ofList_eq_iff.mpr p⟩
  · rintro ⟨codes,rfl⟩
    exact ⟨_,isPick k r _,rfl⟩

end RelationalTests.SqliteDistinct
