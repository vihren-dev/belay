module

public import Belay.Sqlite.Model.Bags.Bag
public import Belay.Sqlite.Model.Bags.Choice
public import Belay.Sqlite.Model.Bags.Window
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Choice
import all Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Window

public section

set_option doc.verso true

/-! Laws for windowing ranked bags by offset and limit. -/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- For any row, a window with no offset or limit keeps its singleton ranking.
Proof sketch: the only group is nonempty and the window takes its entire bag. -/
theorem window_singleton (x : α) :
    window 0 none [Bag.ofList [x]] = pure [Bag.ofList [x]] := by
  simp [window, Bag.take_of_card_le]

/-- For each offset {lit}`skip`, limit {lit}`keep` and ranking {lit}`r`: the lists that the window of {lit}`r`
permits are exactly the slices of the lists that {lit}`r` permits. The structural window agrees
with OFFSET and LIMIT applied to each list that SQLite may produce.
Proof sketch: induction on {lit}`r`. A skipped group shifts the offset. In a cut group, the lists
of a sub-bag of the right size are the middle slices of the arrangements of the group
({name}`Bag.take_bind_arrange`); the rest of the limit goes to the later groups. -/
theorem window_arrange (skip : Nat) (keep : Option Nat) (r : Ranked α) :
    (r.window skip keep >>= arrange) = (slice skip keep <$> r.arrange) := by
  induction r generalizing skip keep with
  | nil => exact ND.ext fun L => by cases keep <;> simp [window, slice]
  | cons g gs ih =>
    refine ND.ext fun L => ?_
    have card_of (l : List α) (hl : g.arrange l) : g.card = l.length := by rw [← hl]; rfl
    have short_case (keep : Option Nat) (short : g.card ≤ skip) :
        (window (skip - g.card) keep gs >>= arrange) L ↔
          (slice skip keep <$> arrange (g :: gs)) L := by
      have e (l m : List α) (hl : g.arrange l) :
          slice skip keep (l ++ m) = slice (skip - g.card) keep m := by
        rw [slice_append_of_length_le _ _ _ (card_of l hl ▸ short), card_of l hl]
      rw [ih]
      constructor
      · rintro ⟨m, hm, rfl⟩
        obtain ⟨l, hl⟩ := g.arrange_nonempty
        exact ⟨l ++ m, ⟨l, hl, m, hm, rfl⟩, (e l m hl).symm⟩
      · rintro ⟨_, ⟨l, hl, m, hm, rfl⟩, rfl⟩
        exact ⟨m, hm, e l m hl⟩
    match keep with
    | none =>
      rw [window]
      split
      · exact short_case none ‹_›
      have C := Bag.take_bind_arrange g skip (g.card - skip) (by omega)
      have e (l m : List α) (hl : g.arrange l) :
          slice skip none (l ++ m) = (l.drop skip).take (g.card - skip) ++ m := by
        rw [slice_none_append (l := l) skip m (by rw [← card_of l hl]; omega), card_of l hl]
      constructor
      · rintro ⟨_, ⟨kept, hk, rfl⟩, l₁, h₁, m, hm, rfl⟩
        obtain ⟨l, hl, rfl⟩ := (C l₁).mp ⟨kept, hk, h₁⟩
        exact ⟨l ++ m, ⟨l, hl, m, hm, rfl⟩, (e l m hl).symm⟩
      · rintro ⟨_, ⟨l, hl, m, hm, rfl⟩, rfl⟩
        obtain ⟨kept, hk, h₁⟩ := (C _).mpr ⟨l, hl, rfl⟩
        exact ⟨kept :: gs, ⟨kept, hk, rfl⟩, _, h₁, m, hm, e l m hl⟩
    | some 0 =>
      rw [window]
      split
      · exact short_case (some 0) ‹_›
      constructor
      · rintro ⟨_, rfl, rfl⟩
        obtain ⟨L₀, h₀⟩ := arrange_nonempty (g :: gs)
        exact ⟨L₀, h₀, (by simp [slice] : [] = slice skip (some 0) L₀)⟩
      · rintro ⟨L₀, _, rfl⟩
        exact ⟨[], rfl, (by simp [slice] : slice skip (some 0) L₀ = [])⟩
    | some (n + 1) =>
      rw [window]
      split
      · exact short_case (some (n + 1)) ‹_›
      have C := Bag.take_bind_arrange g skip (min (n + 1) (g.card - skip)) (by omega)
      have IH := congrFun (ih 0 (some (n + 1 - min (n + 1) (g.card - skip))))
      have e (l m : List α) (hl : g.arrange l) :
          slice skip (some (n + 1)) (l ++ m) = (l.drop skip).take (min (n + 1) (g.card - skip))
            ++ slice 0 (some (n + 1 - min (n + 1) (g.card - skip))) m := by
        rw [slice_some_append (l := l) skip (n + 1) m (by rw [← card_of l hl]; omega),
          card_of l hl]
      constructor
      · rintro ⟨_, ⟨kept, hk, rest, hrest, rfl⟩, l₁, h₁, m', hm', rfl⟩
        obtain ⟨l, hl, rfl⟩ := (C l₁).mp ⟨kept, hk, h₁⟩
        obtain ⟨m, hm, rfl⟩ := (IH m').mp ⟨rest, hrest, hm'⟩
        exact ⟨l ++ m, ⟨l, hl, m, hm, rfl⟩, (e l m hl).symm⟩
      · rintro ⟨_, ⟨l, hl, m, hm, rfl⟩, rfl⟩
        obtain ⟨kept, hk, h₁⟩ := (C _).mpr ⟨l, hl, rfl⟩
        obtain ⟨rest, hrest, hm'⟩ := (IH _).mpr ⟨m, hm, rfl⟩
        exact ⟨kept :: rest, ⟨kept, hk, rest, hrest, rfl⟩, _, h₁, _, hm', e l m hl⟩

end Ranked

/-! Laws and characterizing equations for list-level windowing over tie groups. -/

variable {α : Type}

namespace Bag

/-- For each bag {lit}`g`, all numbers {lit}`skip` and {lit}`j` with {lit}`skip + j ≤ card g`, and
each bag {lit}`k`: LIMIT {lit}`j` on {lit}`g` permits {lit}`k` if and only if an arrangement
{lit}`c` of {lit}`g` exists such that {lit}`k` is the bag of the {lit}`j` rows of {lit}`c` after
its first {lit}`skip` rows.
Proof sketch: {name}`take_bind_arrange`, with a list of {lit}`k` in one direction and the bag of
the slice in the other. -/
theorem take_iff_slice (g : Bag α) (skip j : Nat) (fits : skip + j ≤ g.card) (k : Bag α) :
    g.take j k ↔ ∃ c, ofList c = g ∧ k = ofList ((c.drop skip).take j) := by
  constructor
  · intro hk
    obtain ⟨l₁, rfl⟩ := exists_ofList k
    obtain ⟨c, hc, rfl⟩ := (take_bind_arrange g skip j fits l₁).mp ⟨_, hk, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨k', hk', e⟩ := (take_bind_arrange g skip j fits _).mpr ⟨c, hc, rfl⟩
    exact e ▸ hk'

end Bag

namespace Ranked

/-- For every offset and limit, a window on an empty list of groups has no groups. -/
@[simp] theorem windowLists_nil (skip : Nat) (keep : Option Nat) :
    windowLists skip keep ([] : List (List α)) = [] := by rfl

/-- For each window, all lists {lit}`c` and {lit}`cs`, and each number {lit}`m` that is the
length of {lit}`c`: {name}`windowLists` of {lit}`c :: cs` is its definition with {lit}`m` in place
of the length of {lit}`c`. -/
private theorem windowLists_cons (skip : Nat) (keep : Option Nat) {c : List α} (cs : List (List α))
    {m : Nat} (h : c.length = m) : windowLists skip keep (c :: cs) =
      if m ≤ skip then windowLists (skip - m) keep cs
      else match keep with
        | none => c.drop skip :: cs
        | some 0 => []
        | some (n + 1) => (c.drop skip).take (min (n + 1) (m - skip)) ::
            windowLists 0 (some (n + 1 - min (n + 1) (m - skip))) cs := by
  subst h; rfl

/-- For every offset {lit}`skip`, limit {lit}`keep`, first group {lit}`g`, and remaining groups
{lit}`gs`, {name}`windowLists` unfolds on {lit}`g :: gs` into four cases:
- if {lit}`g` has length at most {lit}`skip`, skip {lit}`g` and apply {name}`windowLists` to {lit}`gs` with offset {lit}`skip - g.length`;
- otherwise, if {lit}`keep` is {lit}`none`, drop {lit}`skip` rows from {lit}`g` and keep all later groups {lit}`gs` unchanged;
- otherwise, if {lit}`keep` is {lit}`some 0`, return the empty list of groups;
- otherwise, if {lit}`keep` is {lit}`some (n + 1)`, keep {lit}`min (n + 1) (g.length - skip)` rows from {lit}`g.drop skip` and apply {name}`windowLists` with offset {lit}`0` and the remaining limit to {lit}`gs`.
Proof sketch: by the definition of {name}`windowLists`, by {lit}`rfl` on the visible body. -/
theorem Equations.windowLists_cons (skip : Nat) (keep : Option Nat) (g : List α) (gs : List (List α)) :
    windowLists skip keep (g :: gs) =
      if g.length ≤ skip then windowLists (skip - g.length) keep gs
      else match keep with
        | none => g.drop skip :: gs
        | some 0 => []
        | some (n + 1) => (g.drop skip).take (min (n + 1) (g.length - skip)) ::
            windowLists 0 (some (n + 1 - min (n + 1) (g.length - skip))) gs := by rfl

/-- For each window and list {lit}`cs` of groups: the groups of {name}`windowLists`, concatenated,
are the slice of the concatenation of {lit}`cs`. So the list form of the window gives the rows
that OFFSET and LIMIT take from the sorted list of rows.
Proof sketch: induction on {lit}`cs`, with the laws of a slice of a concatenation
({name}`slice_append_of_length_le`, {name}`slice_none_append`, {name}`slice_some_append`). -/
theorem flatten_windowLists (skip : Nat) (keep : Option Nat) (cs : List (List α)) :
    (windowLists skip keep cs).flatten = slice skip keep cs.flatten := by
  induction cs generalizing skip keep with
  | nil => cases keep <;> simp [windowLists, slice]
  | cons c cs ih =>
    rw [windowLists_cons skip keep cs rfl, List.flatten_cons]
    split
    · rw [ih, slice_append_of_length_le _ _ _ ‹_›]
    · match keep with
      | none =>
        rw [slice_none_append _ _ (by omega), List.take_of_length_le (by simp)]; rfl
      | some 0 => simp [slice]
      | some (n + 1) =>
        rw [slice_some_append _ _ _ (by omega)]
        simp only [List.flatten_cons, ih]

/-- For each ranking {lit}`r` there is a list of lists whose bags are the groups of {lit}`r`.
Proof sketch: induction on {lit}`r`, with a list of each group ({name}`Bag.exists_ofList`). -/
theorem exists_lists (r : Ranked α) : ∃ cs : List (List α), cs.map Bag.ofList = r := by
  induction r with
  | nil => exact ⟨[], rfl⟩
  | cons g gs ih =>
    obtain ⟨c, rfl⟩ := Bag.exists_ofList g
    obtain ⟨cs, rfl⟩ := ih
    exact ⟨c :: cs, rfl⟩

/-- For each window and all rankings {lit}`r` and {lit}`w`: the window of {lit}`r` permits
{lit}`w` if and only if an arrangement of each group of {lit}`r` exists (lists {lit}`cs` whose
bags are the groups of {lit}`r`, in order) such that {lit}`w` is {name}`windowLists` of
{lit}`cs`, each group as a bag. So the choice of the window is one arrangement for each group.
Proof sketch: induction on {lit}`r`, by the cases of {name}`window`. A skipped group gives the
window of the other groups. A cut group keeps a sub-bag, which is the bag of a slice of an
arrangement of the group ({name}`Bag.take_iff_slice`); the other groups follow by induction. -/
theorem window_iff (skip : Nat) (keep : Option Nat) (r w : Ranked α) :
    r.window skip keep w ↔
      ∃ cs : List (List α), cs.map Bag.ofList = r ∧
        w = (windowLists skip keep cs).map Bag.ofList := by
  induction r generalizing skip keep w with
  | nil =>
    simp only [List.map_eq_nil_iff, exists_eq_left]
    cases keep <;> simp [window, windowLists]
  | cons g gs ih =>
    have rhs (F : List (List α) → Ranked α) :
        (∃ cs : List (List α), cs.map Bag.ofList = g :: gs ∧ w = F cs) ↔
          ∃ c, Bag.ofList c = g ∧ ∃ cs, cs.map Bag.ofList = gs ∧ w = F (c :: cs) := by
      constructor
      · rintro ⟨_ | ⟨c, cs⟩, e, hw⟩
        · cases e
        · obtain ⟨hc, hcs⟩ := List.cons.inj e
          exact ⟨c, hc, cs, hcs, hw⟩
      · rintro ⟨c, hc, cs, hcs, hw⟩
        exact ⟨c :: cs, by rw [List.map_cons, hc, hcs], hw⟩
    rw [rhs]
    have length_of {c : List α} (hc : Bag.ofList c = g) : c.length = g.card := by rw [← hc]; rfl
    obtain ⟨c₀, hc₀⟩ := Bag.exists_ofList g
    obtain ⟨cs₀, hcs₀⟩ := exists_lists gs
    have lists (c : List α) (hc : Bag.ofList c = g) (cs : List (List α)) :=
      windowLists_cons skip keep cs (length_of hc)
    by_cases short : g.card ≤ skip
    · simp only [window, short, ↓reduceIte, ih]
      constructor
      · rintro ⟨cs, hcs, rfl⟩
        exact ⟨c₀, hc₀, cs, hcs, by simp only [lists c₀ hc₀, short, ↓reduceIte]⟩
      · rintro ⟨c, hc, cs, hcs, rfl⟩
        exact ⟨cs, hcs, by simp only [lists c hc, short, ↓reduceIte]⟩
    match keep with
    | none =>
      simp only [window, short, ↓reduceIte]
      have slice := Bag.take_iff_slice g skip (g.card - skip) (by omega)
      have whole (c : List α) (hc : Bag.ofList c = g) :
          (c.drop skip).take (g.card - skip) = c.drop skip :=
        List.take_of_length_le (by simp [length_of hc])
      simp only [ND.bind_apply, ND.pure_apply]
      constructor
      · rintro ⟨kept, hk, rfl⟩
        obtain ⟨c, hc, rfl⟩ := (slice kept).mp hk
        refine ⟨c, hc, cs₀, hcs₀, ?_⟩
        simp only [lists c hc, short, ↓reduceIte, whole c hc, List.map_cons, hcs₀]
      · rintro ⟨c, hc, cs, hcs, rfl⟩
        refine ⟨_, (slice _).mpr ⟨c, hc, rfl⟩, ?_⟩
        simp only [lists c hc, short, ↓reduceIte, whole c hc, List.map_cons, hcs]
    | some 0 =>
      simp only [window, short, ↓reduceIte]
      simp only [ND.pure_apply]
      constructor
      · rintro rfl
        exact ⟨c₀, hc₀, cs₀, hcs₀, by simp only [lists c₀ hc₀, short, ↓reduceIte, List.map_nil]⟩
      · rintro ⟨c, hc, cs, _, rfl⟩
        simp only [lists c hc, short, ↓reduceIte, List.map_nil]
    | some (n + 1) =>
      simp only [window, short, ↓reduceIte]
      have slice := Bag.take_iff_slice g skip (min (n + 1) (g.card - skip)) (by omega)
      simp only [ND.bind_apply, ND.pure_apply, ih]
      constructor
      · rintro ⟨kept, hk, rest, ⟨cs, hcs, rfl⟩, rfl⟩
        obtain ⟨c, hc, rfl⟩ := (slice kept).mp hk
        exact ⟨c, hc, cs, hcs, by simp only [lists c hc, short, ↓reduceIte, List.map_cons]⟩
      · rintro ⟨c, hc, cs, hcs, rfl⟩
        refine ⟨_, (slice _).mpr ⟨c, hc, rfl⟩, _, ⟨cs, hcs, rfl⟩, ?_⟩
        simp only [lists c hc, short, ↓reduceIte, List.map_cons]

export Equations (windowLists_cons)

/-!
# The laws of the results of a window over tie groups as lists

{name}`Belay.Sqlite.Model.Bags.Ranked.windowResults` lists exactly the results that
{name}`Belay.Sqlite.Model.Bags.Ranked.window` permits, also for SQLite's OFFSET and LIMIT.
-/

/-- For each decision of equality of bags, offset {lit}`skip`, limit {lit}`keep`, list of groups
{lit}`gs` and ranking {lit}`r`: {lit}`r` is in {lit}`windowResults skip keep gs` if and only if the
window of the groups of {lit}`gs`, each as a bag, permits {lit}`r`.
Proof sketch: induction on {lit}`gs`. Each case of {lit}`windowResults` is the case of
{name}`window` with the same condition, and the results of LIMIT on a group are the results of
{name}`Bag.take` ({name}`Bag.mem_subBagsOf`). -/
theorem mem_windowResults [DecidableEq (Bag α)] (skip : Nat) (keep : Option Nat)
    (gs : List (List α)) (r : Ranked α) :
    r ∈ windowResults skip keep gs ↔ window skip keep (gs.map Bag.ofList) r := by
  induction gs generalizing skip keep r with
  | nil => simp [windowResults, window]
  | cons g gs ih =>
    rw [List.map_cons]
    unfold windowResults window
    rw [Bag.card_ofList]
    split
    · exact ih ..
    · rcases keep with _ | _ | n
      · simp only [List.mem_map, Bag.mem_subBagsOf, ND.bind_apply, ND.pure_apply]
        exact ⟨fun ⟨kept, hk, e⟩ => ⟨kept, hk, e.symm⟩, fun ⟨kept, hk, e⟩ => ⟨kept, hk, e.symm⟩⟩
      · simp
      · simp only [List.mem_flatMap, List.mem_map, Bag.mem_subBagsOf, ih, ND.bind_apply,
          ND.pure_apply]
        constructor
        · rintro ⟨kept, hk, rest, hrest, rfl⟩
          exact ⟨kept, hk, rest, hrest, rfl⟩
        · rintro ⟨kept, hk, rest, hrest, rfl⟩
          exact ⟨kept, hk, rest, hrest, rfl⟩

/-- For each decision of equality of bags, all integers {lit}`offset` and {lit}`limit`, list of
groups {lit}`gs` and ranking {lit}`r`: {lit}`r` is a result of SQLite's OFFSET {lit}`offset` and
LIMIT {lit}`limit` over the groups of {lit}`gs` ({name}`sqliteOffset`, {name}`sqliteLimit`) if and only
if the window of the groups of {lit}`gs`, each as a bag, permits {lit}`r`.
Proof sketch: an instance of {name}`mem_windowResults`. -/
theorem mem_windowResults_sqlite [DecidableEq (Bag α)] (offset limit : Int)
    (gs : List (List α)) (r : Ranked α) :
    r ∈ windowResults (sqliteOffset offset) (sqliteLimit limit) gs ↔
      window (sqliteOffset offset) (sqliteLimit limit) (gs.map Bag.ofList) r :=
  mem_windowResults ..

/-! A zero limit leaves no group in any ranking. -/

/-- For each offset {lit}`skip` and ranking {lit}`r`: the window with {lit}`LIMIT 0` permits only
the empty ranking. Proof sketch: induction on {lit}`r`; a skipped group shifts the offset, and the
first group that is not skipped meets the limit 0. -/
theorem window_zero (skip : Nat) (r : Ranked α) : r.window skip (some 0) = pure [] := by
  induction r generalizing skip with
  | nil => rfl
  | cons g gs ih =>
    simp only [window]
    split
    · exact ih _
    · rfl

/-- For each offset {lit}`skip` and list of groups {lit}`gs`: the window with {lit}`LIMIT 0` keeps
no group ({name}`windowLists`). Proof sketch: as {name}`window_zero`. -/
theorem windowLists_zero (skip : Nat) (gs : List (List α)) : windowLists skip (some 0) gs = [] := by
  induction gs generalizing skip with
  | nil => rfl
  | cons g gs ih =>
    simp only [windowLists]
    split
    · exact ih _
    · rfl

/-- For each offset {lit}`skip` and list of groups {lit}`gs`: the list of the results of the
window with {lit}`LIMIT 0` ({name}`windowResults`) is the empty ranking only. Proof sketch: as
{name}`window_zero`. -/
theorem windowResults_zero [DecidableEq (Bag α)] (skip : Nat) (gs : List (List α)) :
    windowResults skip (some 0) gs = [[]] := by
  induction gs generalizing skip with
  | nil => rfl
  | cons g gs ih =>
    simp only [windowResults]
    split
    · exact ih _
    · rfl

end Ranked

end Belay.Sqlite.Model.Bags
