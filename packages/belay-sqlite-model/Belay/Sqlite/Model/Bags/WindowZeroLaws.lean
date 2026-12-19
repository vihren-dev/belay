module

public import Belay.Sqlite.Model.Bags.Window
public import Belay.Sqlite.Model.Bags.WindowLists
public import Belay.Sqlite.Model.Bags.WindowResults
import all Belay.Sqlite.Model.Bags.Window
import all Belay.Sqlite.Model.Bags.WindowLists
import all Belay.Sqlite.Model.Bags.WindowResults

public section

set_option doc.verso true

/-! A zero limit leaves no group in any ranking. -/

namespace Belay.Sqlite.Model.Bags.Ranked

variable {α : Type}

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

end Belay.Sqlite.Model.Bags.Ranked
