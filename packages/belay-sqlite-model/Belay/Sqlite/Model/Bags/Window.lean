module

public import Belay.Sqlite.Model.Bags.Ranked
import Belay.Sqlite.Model.Bags.Choice

public section

set_option doc.verso true

/-!
# OFFSET and LIMIT over ranked rows

{lit}`Ranked.window skip keep r` applies OFFSET {lit}`skip` and LIMIT {lit}`keep` to ranked rows group by
group. Groups before the window are skipped, groups inside it are kept, and a group that the
window cuts keeps a sub-bag of the right size. The lists that the window permits are the
slices of the lists that {lit}`r` permits ({lit}`window_arrange`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- OFFSET {lit}`skip` and LIMIT {lit}`keep` over ranked rows. A group with at most {lit}`skip` rows is
skipped. The first group with more rows keeps {lit}`card - skip` rows, or fewer when the limit
ends inside it; SQLite chooses which rows. Without a limit the later groups are kept. With a
limit the later groups get the rest of the limit. One group can be cut on both sides. For
example, OFFSET 1 and LIMIT 1 over {lit}`[{a, b}, {c}]` permit {lit}`[{a}]` and {lit}`[{b}]`. Without
OFFSET and LIMIT, use {lit}`skip := 0` and {lit}`keep := none`. -/
def window : Nat → Option Nat → Ranked α → ND (Ranked α)
  | _, _, [] => pure []
  | skip, keep, g :: gs =>
    if g.card ≤ skip then window (skip - g.card) keep gs
    else match keep with
      | none => do
        let kept ← g.take (g.card - skip)
        pure (kept :: gs)
      | some 0 => pure []
      | some (n + 1) => do
        let kept ← g.take (min (n + 1) (g.card - skip))
        let rest ← window 0 (some (n + 1 - min (n + 1) (g.card - skip))) gs
        pure (kept :: rest)

end Ranked

end Belay.Sqlite.Model.Bags
