import BelayRelational.Finite.Laws
import BelayFoundations.Math.Summary
import BelayRelational.Keys

set_option doc.verso true

/-! Equations for substituting classifiers, partitioning and observing selections. -/
namespace Belay.Relational.Keys
open BelayFoundations
variable {A B I K L : Type}

/-- Every equivalence admits an exact mathematical key given by the quotient constructor. Proof
sketch. Use soundness and exactness of quotient equality in opposite directions. -/
theorem quotient_exact (s : Setoid A) : Exact s (Quotient.mk s) :=
  fun _ _ => ⟨Quotient.exact, Quotient.sound⟩

/-- Given an exact classifier, it suffices to determine an observation exactly when that observation
agrees on every related pair. Proof sketch. Replace label equality by the given equivalence in both
directions. -/
theorem enough {s : Setoid A} {f : A → K} (hf : Exact s f) (q : A → B) :
    Summary.Enough f q ↔ ∀ x y, s.r x y → q x = q y := by
  unfold Summary.Enough
  exact ⟨fun h x y e => h x y ((hf x y).mpr e), fun h x y e => h x y ((hf x y).mp e)⟩

/-- For every normalizer and input, normalizing the canonical result returns that same result. Proof
sketch. Apply consistency to preservation of the input class. -/
theorem Normalizer.idempotent {s : Setoid A} (n : Normalizer s) (a : A) :
    n.norm (n.norm a) = n.norm a :=
  n.consistent _ _ (n.preserves a)

/-- Two canonical outputs coincide exactly when the original inputs are equivalent. Proof sketch. Use
symmetry and transitivity through the common representative. Consistency proves the reverse direction.
-/
theorem Normalizer.exact {s : Setoid A} (n : Normalizer s) : Exact s n.norm := by
  intro x y
  refine ⟨fun e => ?_, n.consistent x y⟩
  have hx := n.preserves x
  rw [e] at hx
  exact s.iseqv.trans (s.iseqv.symm hx) (n.preserves y)

/-- With key coverage, testing key equality and the predicate together accepts exactly the predicate
matches for every pair. Proof sketch. Discard the extra conjunct in one direction and recover it from
coverage in the other. -/
theorem Covers.recheck {p : A → B → Prop} {l : A → K} {r : B → K}
    (h : Covers p l r) (a : A) (b : B) : (l a = r b ∧ p a b) ↔ p a b :=
  ⟨And.right, fun e => ⟨h a b e,e⟩⟩

variable [DecidableEq K] {k : A → K} {r : Family I A}

/-- An input belongs to a class list exactly when it occurs in the original list and has the given
key. Proof sketch. Reduce filter membership and the equality decision. -/
theorem mem_members (k : A → K) (xs : List A) (c : K) (a : A) :
    a ∈ members k xs c ↔ a ∈ xs ∧ k a = c := by simp [members]

/-- For every list and key, class length equals the multiplicity of that key after projection,
including zero for an absent class. Proof sketch. Express both counts as lengths of filtered lists. -/
theorem size (k : A → K) (xs : List A) (c : K) :
    (members k xs c).length = ListModel.bag (xs.map k) c := by
  simp [ListModel.bag, List.count_eq_length_filter, List.filter_map, members]
  rfl

/-- Permuting the input only permutes its distinct labels. Proof sketch. Both label lists are
duplicate-free and have the same members. -/
theorem labels_perm (k : A → K) {xs ys : List A} (h : xs.Perm ys) :
    (labels k xs).ids.Perm (labels k ys).ids := by
  rw [List.perm_ext_iff_of_nodup (labels k xs).unique (labels k ys).unique]
  simp [h.mem_iff]

/-- For any key, permuting the input only permutes its members in that class. Proof sketch. Filter the
input permutation by key equality. -/
theorem members_perm (k : A → K) {xs ys : List A} (h : xs.Perm ys) (c : K) :
    (members k xs c).Perm (members k ys c) := h.filter _

/-- For every family and label, erasing IDs after taking the fiber gives exactly the payloads selected
by that key in input order. Proof sketch. Apply the payload selection equation. -/
@[simp] theorem rows_fiber (k : A → K) (r : Family I A) (c : K) :
    (fiber k r c).rows = members k r.rows c := Family.rows_select ..

/-- For every family the outer group domain is exactly the domain of present labels. Proof sketch. Use
the domain law for tabulation. -/
@[simp] theorem domain_groups (k : A → K) (r : Family I A) :
    (groups k r).domain = labels k r.rows := Family.domain_tabulate ..

/-- For every key a group lookup returns its whole fiber if present and no entry otherwise. Proof
sketch. Split on presence. Use a tabulated occurrence or absence from the domain. -/
theorem lookup_groups (k : A → K) (r : Family I A) (c : K) :
    (groups k r).lookup? c =
      if c ∈ (labels k r.rows).ids then some (fiber k r c) else none := by
  split
  · rename_i h
    apply (Family.lookup_some ..).mpr
    exact Family.mem_tabulate (labels k r.rows) (fun d _ => fiber k r d) c h
  · simp_all

/-- Given two exact classifiers for one equivalence, taking the class of any pivot yields identical
occurrence lists even if label types differ. Proof sketch. Both filters test the same relation to the
pivot. -/
theorem same_fiber [DecidableEq L] {s : Setoid A} {l : A → L}
    (hk : Exact s k) (hl : Exact s l) (r : Family I A) (a : A) :
    fiber k r (k a) = fiber l r (l a) := by
  apply Family.ext
  apply List.filter_congr
  intro o _
  simp [hk _ _, hl _ _]

/-- For every active occurrence and present class, fiber membership is equivalent to its
classification equaling that class. Proof sketch. Use source membership to discharge the first
conjunct and compare subtype values. -/
theorem partition (k : A → K) (o : Active r) (c : Present k r) :
    o.val ∈ (fiber k r c.val).occurrences ↔ classify k o = c := by
  rw [mem_fiber, Subtype.ext_iff]
  exact ⟨And.right, fun h => ⟨o.property,h⟩⟩

/-- For every section and present label, the chosen occurrence belongs to that fiber. Proof sketch.
Apply the partition equivalence to the section witness. -/
theorem Section.member (s : Section k r) (c : Present k r) :
    (s.pick c).val ∈ (fiber k r c.val).occurrences :=
  (partition ..).mpr (s.witness c)

/-- If a section chooses the same active occurrence for two labels, those labels are equal. Proof
sketch. Classify the common occurrence and use both witness equations. -/
theorem Section.separate (s : Section k r) {c d : Present k r}
    (h : s.pick c = s.pick d) : c = d := by
  rw [← s.witness c, ← s.witness d, h]

/-- For a fixed section, selecting again at the label of the selected occurrence returns the same
occurrence. Proof sketch. Rewrite the label by the section witness. -/
theorem Section.stable (s : Section k r) (c : Present k r) :
    s.pick (classify k (s.pick c)) = s.pick c := congrArg s.pick (s.witness c)

/-- Every section, including the empty one, arises from some assignment of valid positions. Proof
sketch. Choose a position for each membership witness and identify the pick functions by
extensionality. -/
theorem complete (s : Section k r) : ∃ pos, choose k r pos = s := by
  have h := fun c => List.get_of_mem (s.member c)
  refine ⟨fun c => Classical.choose (h c), ?_⟩
  have e : (choose k r (fun c => Classical.choose (h c))).pick = s.pick :=
    funext fun c => Subtype.ext (Classical.choose_spec (h c))
  cases s
  simp_all [choose]

/-- For every present label, lookup in the materialized section returns its chosen source occurrence.
Proof sketch. Exhibit that occurrence in the tabulation and use uniqueness of lookup. -/
theorem lookup_representatives (s : Section k r) (c : Present k r) :
    (representatives s).lookup? c.val = some (s.pick c).val := by
  apply (Family.lookup_some ..).mpr
  exact Family.mem_tabulate (labels k r.rows) (fun d h => (s.pick ⟨d,h⟩).val) _ c.property

/-- If classification determines an observation on all active rows, replacing any row by its class
representative preserves that observation. Proof sketch. Both rows classify to the same label. -/
theorem Section.observe (s : Section k r) (q : Active r → B)
    (h : Summary.Enough (classify k (r := r)) q) (o : Active r) :
    q (s.pick (classify k o)) = q o := h _ _ (s.witness _)

/-- For any fixed section, replacing every active row by its pick preserves an observation exactly when classification determines it. Empty input satisfies both sides. Proof sketch. Compare two rows through their common pick. The converse follows by {name}`Section.observe`. -/
theorem Section.observe_iff (s : Section k r) (q : Active r → B) :
    (∀ o, q (s.pick (classify k o)) = q o) ↔ Summary.Enough (classify k (r := r)) q := by
  refine ⟨fun h x y e => ?_, s.observe q⟩
  rw [← h x, ← h y, e]

/-- Appending rows only appends new labels, never reorders existing labels. An empty extension changes
nothing. Proof sketch. Expand duplicate removal on the append. -/
theorem labels_prefix (k : A → K) (xs ys : List A) :
    (labels k xs).ids <+: (labels k (xs ++ ys)).ids := by
  simp only [labels,List.map_append,List.eraseDups_append]
  exact ⟨_,rfl⟩

/-- Looking up any member of a finite list of keys recovers its recorded value.
Proof sketch. Induct on the list and split on equality with its head. -/
private theorem record (f : K → Nat) (ks : List K) (c : K) (h : c ∈ ks) :
    position (ks.map fun k => (k,f k)) c = f c := by
  induction ks with
  | nil => contradiction
  | cons a ks ih =>
    by_cases e : c = a
    · subst a; simp [position]
    · simp [position] at ih
      simpa [position,List.lookup,show (c == a) = false from by simp [e]] using
        ih ((List.mem_cons.mp h).resolve_left e)

variable (k r)

/-- Every legal section has a finite encoding, including the empty section. Proof sketch. Record the
bounded positions on the active keys and reduce each remainder. -/
theorem choose_complete (s : Keys.Section k r) : ∃ codes, chooseMod k r codes = s := by
  obtain ⟨pos,rfl⟩ := Keys.complete s
  let ks := (Keys.labels k r.rows).ids
  let f := fun c : K => if h : c ∈ ks then (pos ⟨c,h⟩).val else 0
  refine ⟨ks.map fun c => (c,f c),?_⟩
  apply congrArg (Keys.choose k r)
  funext c
  apply Fin.ext
  change position _ c.val % _ = _
  rw [record f ks c.val c.property]
  simp only [f,dite_eq_left (show c.val ∈ ks from c.property),Nat.mod_eq_of_lt (pos c).isLt]

end Belay.Relational.Keys
