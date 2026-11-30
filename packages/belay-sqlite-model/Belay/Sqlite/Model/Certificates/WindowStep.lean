import Belay.Sqlite.Model.Certificates.Arrange
import Belay.Sqlite.Model.Bags.WindowLists

set_option doc.verso true

/-!
# OFFSET and LIMIT as a step that chooses

{lit}`Step.window skip keep` is OFFSET {lit}`skip` and LIMIT {lit}`keep` over ranked rows. Its
input is the tie groups of the sorted rows, each as a list, and its choice is one arrangement of
each tie group. The arrangement of a group that the window cuts selects the rows that the window
keeps of it: SQLite chooses them. The order inside a group of the result is not a choice: the
result keeps each tie group as a bag, so arrangements that keep the same rows show the same
result. The default choice is the groups as they are, so the sample is the slice of the sorted
list of rows ({lit}`Step.window_sample_flatten`), as the evaluator computes it.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Step
variable {α : Type} [BEq α]

/-- OFFSET {lit}`skip` and LIMIT {lit}`keep` over the tie groups of ranked rows. The input and the
run are lists of groups, each group a list; the form and the shown result take the bag of each
group. The meaning is {name}`Ranked.window`, the choice is an arrangement of each group, valid
when each is a permutation of its group ({name}`validEach` of {name}`arrange`), and the run is
{name}`Ranked.windowLists` of the arrangements. Without OFFSET and LIMIT, use {lit}`skip := 0`
and {lit}`keep := none`. -/
def window (skip : Nat) (keep : Option Nat) :
    Step (List (List α)) (List (List α)) (List (List α)) (Ranked α) (Ranked α) where
  form gs := gs.map Bag.ofList
  shown ws := ws.map Bag.ofList
  meaning r := r.window skip keep
  valid gs cs := arrange.validEach gs cs
  default gs := gs
  stepWith _ cs := Ranked.windowLists skip keep cs

/-- For each row type whose Boolean equality agrees with equality ({name}`LawfulBEq`), offset
{lit}`skip` and limit {lit}`keep`, the window step is lawful: for each list
{lit}`gs` of tie groups, the window of the groups, each as a bag, permits a ranking {lit}`w` if
and only if an arrangement of each group exists whose run shows {lit}`w`; and the groups as they
are form a valid choice.
Proof sketch: {name}`Ranked.window_iff` gives the arrangements, and
{name}`validEach_arrange_iff` says that they are exactly the valid choices. -/
theorem lawful_window [LawfulBEq α] (skip : Nat) (keep : Option Nat) :
    (window skip keep : Step (List (List α)) _ _ _ _).Lawful where
  meaning_iff gs w := by
    show Ranked.window skip keep (gs.map Bag.ofList) w ↔ ∃ cs, arrange.validEach gs cs = true ∧ _
    simp only [Ranked.window_iff, validEach_arrange_iff]
    rfl
  valid_default gs := (validEach_arrange_iff gs gs).mpr rfl

/-- For each window, list {lit}`gs` of tie groups and choice {lit}`cs`, valid or not: the rows of
the run, in order, are the slice of the concatenation of the lists of {lit}`cs`. -/
theorem window_flatten (skip : Nat) (keep : Option Nat) (gs cs : List (List α)) :
    ((window skip keep).stepWith gs cs).flatten = slice skip keep cs.flatten :=
  Ranked.flatten_windowLists skip keep cs

/-- For each window and list {lit}`gs` of tie groups: the rows of the sample, in order, are the
slice of the concatenation of {lit}`gs`. When {lit}`gs` are the tie groups of the sorted rows, this
is the list that OFFSET and LIMIT take from the sorted rows, as the list evaluator computes it. -/
theorem window_sample_flatten (skip : Nat) (keep : Option Nat) (gs : List (List α)) :
    ((window skip keep).sample gs).flatten = slice skip keep gs.flatten :=
  Ranked.flatten_windowLists skip keep gs

end Step

end Belay.Sqlite.Model.Certificates
