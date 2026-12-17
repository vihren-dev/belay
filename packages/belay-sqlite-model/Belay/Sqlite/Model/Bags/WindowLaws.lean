module

import Belay.Sqlite.Model.Bags.ChoiceLaws
public import Belay.Sqlite.Model.Bags.Slice
public import Belay.Sqlite.Model.Bags.Window
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.RankedLaws
import Belay.Sqlite.Model.Bags.SliceLaws
import all Belay.Sqlite.Model.Bags.Arrange
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Choice
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Slice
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

end Belay.Sqlite.Model.Bags
