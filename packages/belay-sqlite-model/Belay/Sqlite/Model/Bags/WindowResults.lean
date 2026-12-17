module

public import Belay.Sqlite.Model.Bags.Ranked
public import Belay.Sqlite.Model.Bags.SubBags
import Belay.Sqlite.Model.Bags.Window -- shake: keep (Verso reference to Ranked.window)

public section

set_option doc.verso true

/-!
# The results of a window over tie groups as lists

{name}`Belay.Sqlite.Model.Bags.Ranked.window` gives the meaning of OFFSET and LIMIT over ranked
rows. A model that has the tie groups as lists lists the same results with
{lit}`windowResults`: the groups before the offset are skipped, and a group that the window
cuts gives each result of LIMIT on its rows ({name}`Belay.Sqlite.Model.Bags.Bag.subBagsOf`).
The laws that relate it to {name}`Belay.Sqlite.Model.Bags.Ranked.window` are in
{lit}`WindowResultsLaws.lean`, so that a change of {lit}`windowResults` in a copy of the model
does not break their proofs.
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- The results of OFFSET {lit}`skip` and LIMIT {lit}`keep` over the tie groups {lit}`gs`, each group a
list. {lit}`none` is no LIMIT. A group with at most {lit}`skip` rows is skipped. The first group
with more rows gives each result of LIMIT on its rows with the number of rows that the window
keeps; the later groups are kept, or get the rest of the limit. For example, OFFSET 1 and
LIMIT 1 over the groups {lit}`[[a, b], [c]]` give the results {lit}`[{a}]` and {lit}`[{b}]`. With
no OFFSET and no LIMIT, use {lit}`skip := 0` and {lit}`keep := none`: the one result is the
groups as bags from the first group that is not empty on; the empty groups before it are
skipped, as {name}`window` skips them. -/
def windowResults [DecidableEq (Bag α)] : Nat → Option Nat → List (List α) → List (Ranked α)
  | _, _, [] => [[]]
  | skip, keep, g :: gs =>
    if g.length ≤ skip then windowResults (skip - g.length) keep gs
    else match keep with
      | none => (Bag.subBagsOf (g.length - skip) g).map (· :: gs.map Bag.ofList)
      | some 0 => [[]]
      | some (n + 1) =>
        (Bag.subBagsOf (min (n + 1) (g.length - skip)) g).flatMap fun kept =>
          (windowResults 0 (some (n + 1 - min (n + 1) (g.length - skip))) gs).map (kept :: ·)

end Ranked

end Belay.Sqlite.Model.Bags
