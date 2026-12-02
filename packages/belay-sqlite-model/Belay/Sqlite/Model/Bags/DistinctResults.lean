import Belay.Sqlite.Model.Bags.DistinctPicks

set_option doc.verso true

/-!
# The results of DISTINCT on a list

A model that reads its rows as a list lists the results of
{name}`Belay.Sqlite.Model.Bags.Bag.distinct` with {lit}`distinctResults`: one row of the class of
the first row, then the picks of the rows of the other classes. The law needs a collation that
is an equivalence on the rows.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type} (same : α → α → Bool)

/-- The picks of the rows {lit}`l` under {lit}`same`, for at most {lit}`fuel` rows: each row {lit}`y` of
the class of the first row {lit}`x`, followed by each pick of the rows that are not the same as
{lit}`x`. The fuel makes the recursion structural, so the kernel can evaluate it. For example,
with the equality of the first letter, the picks of {lit}`[ab, ac, b]` are {lit}`[ab, b]` and
{lit}`[ac, b]`. -/
def picksWithin : Nat → List α → List (List α)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, x :: xs =>
    (x :: xs.filter (same x)).flatMap fun y =>
      (picksWithin fuel (xs.filter fun z => !same x z)).map (y :: ·)

/-- The bags of the picks of {lit}`l` under {lit}`same`, each once. When {lit}`same` is an equivalence on
the rows of {lit}`l` (reflexive, symmetric and transitive), these are the results of DISTINCT under
{lit}`same` on the bag of the rows of {lit}`l` ({lit}`mem_distinctResults`). For another {lit}`same`, the
list can miss results that other arrangements of the rows give. Without a collation, use
{lit}`(· == ·)` of a type whose {lit}`==` is lawful: each class then has equal rows, and the one
result is the bag of the rows without duplicates. -/
def distinctResults [DecidableEq (Bag α)] (l : List α) : List (Bag α) :=
  ((picksWithin same l.length l).map ofList).eraseDups

variable (inside : α → Prop)
  (refl : ∀ x, inside x → same x x = true)
  (symm : ∀ x, inside x → ∀ y, inside y → same x y = true → same y x = true)
  (trans : ∀ x, inside x → ∀ y, inside y → ∀ z, inside z →
    same x y = true → same y z = true → same x z = true)
include refl symm trans

/-- For each {lit}`same` that is an equivalence on the rows that satisfy {lit}`inside`, each fuel and
each list {lit}`l` of such rows: each list in {lit}`picksWithin same fuel l` is a pick of {lit}`l`.
Proof sketch: induction on the fuel. The chosen row {lit}`y` is the same as {lit}`x`, so it is the
same as each row of the class of {lit}`x` and as no other row. The rest is a pick of the other
classes. -/
theorem isPick_of_mem_picksWithin : ∀ (fuel : Nat) (l : List α), (∀ x ∈ l, inside x) →
    ∀ p ∈ picksWithin same fuel l, IsPick same l p
  | _, [], _, p, hp => by
    simp only [picksWithin, List.mem_singleton] at hp
    subst hp
    exact ⟨.nil, by simp, by simp⟩
  | 0, _ :: _, _, p, hp => by simp [picksWithin] at hp
  | fuel + 1, x :: xs, hl, p, hp => by
    simp only [picksWithin, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨y, hy, q, hq, rfl⟩ := hp
    have inx := hl x (List.mem_cons_self ..)
    have hxs (z) (hz : z ∈ xs) : inside z := hl z (List.mem_cons_of_mem _ hz)
    obtain ⟨pw, mem, cov⟩ := isPick_of_mem_picksWithin fuel _
      (fun z hz => hxs z ((List.mem_filter.mp hz).1)) q hq
    have xy : same x y = true ∧ y ∈ x :: xs := by
      rcases List.mem_cons.mp hy with rfl | h
      · exact ⟨refl _ inx, List.mem_cons_self ..⟩
      · rw [List.mem_filter] at h
        exact ⟨h.2, List.mem_cons_of_mem _ h.1⟩
    have iny := hl y xy.2
    refine ⟨List.pairwise_cons.mpr ⟨fun w hw => ?_, pw⟩, fun a ha => ?_, fun z hz => ?_⟩
    · have hw' := List.mem_filter.mp (mem w hw)
      cases h : same y w
      · rfl
      · have := trans x inx y iny w (hxs w hw'.1) xy.1 h
        simp [this] at hw'
    · rcases List.mem_cons.mp ha with rfl | h
      · exact xy.2
      · exact List.mem_cons_of_mem _ ((List.mem_filter.mp (mem a h)).1)
    · by_cases xz : same x z = true
      · exact ⟨y, List.mem_cons_self .., trans y iny x inx z (hl z hz) (symm x inx y iny xy.1) xz⟩
      · have zxs : z ∈ xs := (List.mem_cons.mp hz).resolve_left fun e => xz (e ▸ refl x inx)
        obtain ⟨w, hw, wz⟩ := cov z (List.mem_filter.mpr ⟨zxs, by simpa using xz⟩)
        exact ⟨w, List.mem_cons_of_mem _ hw, wz⟩

/-- For each {lit}`same` that is an equivalence on the rows that satisfy {lit}`inside`, each fuel,
each list {lit}`l` of such rows with at most {lit}`fuel` rows and each pick {lit}`p` of {lit}`l`: some list
in {lit}`picksWithin same fuel l` is a permutation of {lit}`p`.
Proof sketch: induction on the fuel. Exactly one row {lit}`y` of {lit}`p` is the same as the first row
{lit}`x` of {lit}`l`: one covers {lit}`x`, and two would be the same as each other. The other rows of
{lit}`p` are a pick of the rows that are not the same as {lit}`x`. -/
theorem exists_mem_picksWithin : ∀ (fuel : Nat) (l p : List α), l.length ≤ fuel →
    (∀ x ∈ l, inside x) → IsPick same l p → ∃ q ∈ picksWithin same fuel l, q.Perm p
  | _, [], p, _, _, ⟨_, mem, _⟩ => by
    have empty : p = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by simpa using mem a ha
    exact ⟨[], by simp [picksWithin], by simp [empty]⟩
  | 0, _ :: _, _, len, _, _ => by simp at len
  | fuel + 1, x :: xs, p, len, hl, ⟨pw, mem, cov⟩ => by
    have inx := hl x (List.mem_cons_self ..)
    have inp (w) (hw : w ∈ p) : inside w := hl w (mem w hw)
    have memA (a) : a ∈ p.filter (same x) ↔ a ∈ p ∧ same x a = true := List.mem_filter
    have pwA := pw.filter (same x)
    obtain ⟨w₀, hw₀, w₀x⟩ := cov x (List.mem_cons_self ..)
    obtain ⟨y, hA⟩ : ∃ y, p.filter (same x) = [y] := by
      rcases hf : p.filter (same x) with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · have := (memA w₀).mpr ⟨hw₀, symm w₀ (inp w₀ hw₀) x inx w₀x⟩
        simp [hf] at this
      · exact ⟨a, rfl⟩
      · rw [hf] at pwA
        have ha := (memA a).mp (by simp [hf])
        have hb := (memA b).mp (by simp [hf])
        have ab : same a b = false := List.rel_of_pairwise_cons pwA (List.mem_cons_self ..)
        have := trans a (inp a ha.1) x inx b (inp b hb.1) (symm x inx a (inp a ha.1) ha.2) hb.2
        simp [ab] at this
    have hy := (memA y).mp (by simp [hA])
    have ycls : y ∈ x :: xs.filter (same x) := by
      rcases List.mem_cons.mp (mem y hy.1) with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, hy.2⟩)
    have pickB : IsPick same (xs.filter fun z => !same x z) (p.filter fun w => !same x w) := by
      refine ⟨pw.filter _, fun a ha => ?_, fun z hz => ?_⟩
      · rw [List.mem_filter] at ha ⊢
        refine ⟨(List.mem_cons.mp (mem a ha.1)).resolve_left fun e => ?_, ha.2⟩
        subst e
        simp [refl a inx] at ha
      · rw [List.mem_filter] at hz
        obtain ⟨w, hw, wz⟩ := cov z (List.mem_cons_of_mem _ hz.1)
        refine ⟨w, List.mem_filter.mpr ⟨hw, ?_⟩, wz⟩
        cases h : same x w
        · rfl
        · have := trans x inx w (inp w hw) z (hl z (List.mem_cons_of_mem _ hz.1)) h wz
          simp [this] at hz
    obtain ⟨q, hq, pq⟩ := exists_mem_picksWithin fuel _ _
      (Nat.le_trans (List.length_filter_le ..) (by simpa using len))
      (fun z hz => hl z (List.mem_cons_of_mem _ ((List.mem_filter.mp hz).1))) pickB
    refine ⟨y :: q, ?_, ?_⟩
    · simp only [picksWithin, List.mem_flatMap, List.mem_map]
      exact ⟨y, ycls, q, hq, rfl⟩
    · have split := List.filter_append_perm (same x) p
      rw [hA] at split
      exact (pq.cons y).trans split

omit refl symm trans

/-- For each decision of equality of bags, each list {lit}`l` and each bag {lit}`c`: if {lit}`same` is an
equivalence on the rows of {lit}`l` (reflexive, symmetric and transitive), then {lit}`c` is in
{lit}`distinctResults same l` if and only if DISTINCT under {lit}`same` on the bag of {lit}`l` permits
{lit}`c`.
Proof sketch: by {name}`distinct_ofList_iff`, DISTINCT permits the bags of the picks of {lit}`l`.
Each list of {name}`picksWithin` is a pick ({name}`isPick_of_mem_picksWithin`), and each pick is a
permutation of one of these lists ({name}`exists_mem_picksWithin`), so the two give the same
bags. -/
theorem mem_distinctResults [DecidableEq (Bag α)] (l : List α)
    (refl : ∀ x ∈ l, same x x = true)
    (symm : ∀ x ∈ l, ∀ y ∈ l, same x y = true → same y x = true)
    (trans : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, same x y = true → same y z = true → same x z = true)
    (c : Bag α) :
    c ∈ distinctResults same l ↔ (ofList l).distinct same c := by
  rw [distinct_ofList_iff same l refl, distinctResults, List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, isPick_of_mem_picksWithin same (· ∈ l) refl symm trans _ l (fun _ h => h) q hq, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, pq⟩ := exists_mem_picksWithin same (· ∈ l) refl symm trans l.length l p
      (Nat.le_refl _) (fun _ h => h) hp
    exact ⟨q, hq, ofList_eq_iff.mpr pq⟩

end Bag

end Belay.Sqlite.Model.Bags
