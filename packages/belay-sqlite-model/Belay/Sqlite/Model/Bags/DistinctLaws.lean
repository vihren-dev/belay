module

public import Belay.Sqlite.Model.Bags.Choice
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Choice
import all Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-! Laws for duplicate-eliminating bag choices. -/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type}

/-- For each test and input list, first occurrences come from scanning the list in
order and appending only new classes. Proof sketch: unfold the fold and its step. -/
theorem firstOfEach_eq (same : α → α → Bool) (rows : List α) :
    firstOfEach same rows = rows.foldl (fun kept x => if kept.any (same · x) then kept else kept ++ [x]) [] := by
  rfl

/-- For every equality test and input bag, DISTINCT can return an output bag exactly
when some ordering of the input gives that bag by keeping the first of each class.
Proof sketch: reduce the map over arrangements and the choice of first rows. -/
theorem distinct_iff (same : α → α → Bool) (input output : Bag α) :
    input.distinct same output ↔ ∃ rows, ofList rows = input ∧
      output = ofList (firstOfEach same rows) := by
  rfl

/-- For each {lit}`same`, each set of rows {lit}`inside` on which {lit}`same` is equality, and all lists {lit}`l`
and {lit}`kept` of rows in {lit}`inside`: if {lit}`kept` has no duplicates, then the fold of {name}`keepFirst`
over {lit}`l` from {lit}`kept` has no duplicates, and its members are the members of {lit}`kept` and of {lit}`l`.
Proof sketch: induction on {lit}`l`. A step keeps {lit}`x` only when no kept row equals {lit}`x`, so no
duplicate appears, and a step that skips {lit}`x` skips a row that is already kept. -/
theorem foldl_keepFirst (same : α → α → Bool) (inside : α → Prop)
    (identifies : ∀ x y, inside x → inside y → (same x y = true ↔ x = y)) :
    ∀ (l kept : List α), (∀ x ∈ kept, inside x) → (∀ x ∈ l, inside x) → kept.Nodup →
      (l.foldl (keepFirst same) kept).Nodup ∧
        ∀ a, a ∈ l.foldl (keepFirst same) kept ↔ a ∈ kept ∨ a ∈ l := by
  intro l
  induction l with
  | nil => intro kept _ _ nd; exact ⟨nd, fun a => by simp⟩
  | cons x l ih =>
    intro kept hk hl nd
    have hx : inside x := hl x (List.mem_cons_self ..)
    have step : (∀ y ∈ keepFirst same kept x, inside y) ∧ (keepFirst same kept x).Nodup ∧
        ∀ a, a ∈ keepFirst same kept x ↔ a ∈ kept ∨ a = x := by
      unfold keepFirst
      split
      · rename_i h
        obtain ⟨y, hy, hs⟩ := List.any_eq_true.mp h
        obtain rfl : y = x := (identifies y x (hk y hy) hx).mp hs
        exact ⟨hk, nd, fun a => ⟨Or.inl, fun h => h.elim id (· ▸ hy)⟩⟩
      · rename_i h
        have notin : x ∉ kept := fun m =>
          h (List.any_eq_true.mpr ⟨x, m, (identifies x x hx hx).mpr rfl⟩)
        refine ⟨fun y hy => ?_, ?_, fun a => by simp⟩
        · rcases List.mem_append.mp hy with m | m
          · exact hk y m
          · rw [List.mem_singleton.mp m]; exact hx
        · exact List.nodup_append.mpr ⟨nd, by simp, fun a ha b hb e =>
            notin (List.mem_singleton.mp hb ▸ e ▸ ha)⟩
    obtain ⟨hk', nd', mem'⟩ := step
    obtain ⟨ndr, memr⟩ := ih _ hk' (fun y hy => hl y (List.mem_cons_of_mem _ hy)) nd'
    refine ⟨ndr, fun a => ?_⟩
    rw [List.foldl_cons, memr, mem', List.mem_cons, or_assoc]

/-- If the comparison agrees with equality on a list, DISTINCT on its bag permits exactly
the bag of the first member of each class in that list. Each arrangement has the same
members. The comparison ensures the selected list contains each member exactly once. -/
theorem distinct_ofList (same : α → α → Bool) (l : List α)
    (identifies : ∀ x ∈ l, ∀ y ∈ l, same x y = true ↔ x = y) :
    (ofList l).distinct same = pure (ofList (firstOfEach same l)) := by
  have facts (m : List α) (pm : m.Perm l) := foldl_keepFirst same (· ∈ ofList l)
    (fun x y hx hy => identifies x hx y hy) m [] (by simp) (fun x hx => pm.mem_iff.mp hx)
    List.nodup_nil
  refine ND.ext fun c => ⟨?_, fun e => ⟨l, rfl, e⟩⟩
  rintro ⟨m, eq, rfl⟩
  have pm := ofList_eq_iff.mp eq
  obtain ⟨ndm, memm⟩ := facts m pm
  obtain ⟨ndl, meml⟩ := facts l (.refl l)
  refine ofList_eq_iff.mpr ((List.perm_ext_iff_of_nodup ndm ndl).mpr fun a => ?_)
  simp only [memm, meml, pm.mem_iff]

/-- If the comparison agrees with equality on the members of a bag, DISTINCT permits
one result bag. Choose an input list and apply {name}`distinct_ofList`. -/
theorem distinct_deterministic (same : α → α → Bool) (b : Bag α)
    (identifies : ∀ x ∈ b, ∀ y ∈ b, same x y = true ↔ x = y) :
    ∃ c, b.distinct same = pure c := by
  obtain ⟨l, rfl⟩ := exists_ofList b
  exact ⟨_, distinct_ofList same l identifies⟩

/-- For a type with a lawful {lit}`==` and each bag {lit}`b`: DISTINCT under {lit}`==` on {lit}`b` is
deterministic. -/
theorem distinct_beq_deterministic [BEq α] [LawfulBEq α] (b : Bag α) :
    ∃ c, b.distinct (· == ·) = pure c :=
  distinct_deterministic _ b fun _ _ _ _ => beq_iff_eq

/-- For each comparison {lit}`same`, list {lit}`l` and row {lit}`x`: if {name}`firstOfEach`
keeps {lit}`x`, then {lit}`x` is a row of {lit}`l`. Proof sketch: induction on {lit}`l`; a step of
the fold keeps the kept rows and adds at most the next row. -/
theorem mem_of_mem_firstOfEach {α : Type} (same : α → α → Bool) {l : List α} {x : α}
    (kept : x ∈ firstOfEach same l) : x ∈ l := by
  have step : ∀ (l start : List α), x ∈ l.foldl (keepFirst same) start → x ∈ start ∨ x ∈ l := by
    intro l
    induction l with
    | nil => exact fun _ inStart => .inl inStart
    | cons head tail ih =>
      intro start member
      rcases ih _ member with inStart | inTail
      · unfold keepFirst at inStart
        split at inStart
        · exact .inl inStart
        · rcases List.mem_append.mp inStart with old | new
          · exact .inl old
          · exact .inr (List.mem_singleton.mp new ▸ List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ inTail)
  exact (step l [] kept).resolve_left List.not_mem_nil

/-! Laws for valid distinct-row picks over bags. -/

variable (same : α → α → Bool)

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

/-! Laws for enumerating distinct-row results of a bag. -/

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
