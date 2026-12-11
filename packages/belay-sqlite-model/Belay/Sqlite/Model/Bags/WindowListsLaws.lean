module

public import Belay.Sqlite.Model.Bags.Choice
public import Belay.Sqlite.Model.Bags.Slice
public import Belay.Sqlite.Model.Bags.Window
public import Belay.Sqlite.Model.Bags.WindowLists
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.SliceLaws
import all Belay.Sqlite.Model.Bags.Arrange
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Choice
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Slice
import all Belay.Sqlite.Model.Bags.Window
import all Belay.Sqlite.Model.Bags.WindowLists

public section

set_option doc.verso true

/-! Laws and characterizing equations for list-level windowing over tie groups. -/

namespace Belay.Sqlite.Model.Bags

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

end Ranked

end Belay.Sqlite.Model.Bags
