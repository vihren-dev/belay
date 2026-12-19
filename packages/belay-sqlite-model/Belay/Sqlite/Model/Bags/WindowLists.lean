module

import Belay.Sqlite.Model.Bags.Window -- shake: keep (Verso reference to Ranked.window)

public section

set_option doc.verso true

/-!
# OFFSET and LIMIT over the tie groups as lists

{lit}`Ranked.windowLists` is the list form of {name}`Belay.Sqlite.Model.Bags.Ranked.window`: it
applies OFFSET and LIMIT to tie groups that are each in one arrangement. A group that the window
cuts keeps a slice of its arrangement, so the arrangement of a cut group is a choice; the order
inside a kept group is not, because the result keeps each group as a bag. The rankings that the
window permits are exactly the results of {lit}`windowLists` on the arrangements of the groups
({lit}`window_iff`), and the concatenation of its groups is the slice of the concatenation of the
arrangements ({lit}`flatten_windowLists`).
-/

namespace Belay.Sqlite.Model.Bags

variable {α : Type}

namespace Ranked

/-- OFFSET {lit}`skip` and LIMIT {lit}`keep` over tie groups in order, each group as a list in one
arrangement. A group with at most {lit}`skip` rows is skipped. The first group with more rows
keeps its rows after the first {lit}`skip`, or fewer when the limit ends inside it. Without a
limit the later groups are kept; with a limit the later groups get the rest of the limit. For
example, OFFSET 1 and LIMIT 1 over {lit}`[[a, b], [c]]` give {lit}`[[b]]`. -/
def windowLists : Nat → Option Nat → List (List α) → List (List α)
  | _, _, [] => []
  | skip, keep, g :: gs =>
    if g.length ≤ skip then windowLists (skip - g.length) keep gs
    else match keep with
      | none => g.drop skip :: gs
      | some 0 => []
      | some (n + 1) =>
        (g.drop skip).take (min (n + 1) (g.length - skip)) ::
          windowLists 0 (some (n + 1 - min (n + 1) (g.length - skip))) gs

end Ranked

end Belay.Sqlite.Model.Bags
