module

public import Belay.Sqlite.Model.Bags.Choice
public import Belay.Sqlite.Model.Bags.Ranked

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

/-!
# The results of a window over tie groups as lists

{name}`Belay.Sqlite.Model.Bags.Ranked.window` gives the meaning of OFFSET and LIMIT over ranked
rows. A model that has the tie groups as lists lists the same results with
{lit}`windowResults`: the groups before the offset are skipped, and a group that the window
cuts gives each result of LIMIT on its rows ({name}`Belay.Sqlite.Model.Bags.Bag.subBagsOf`).
Characterizing laws relate {lit}`windowResults` to {name}`Belay.Sqlite.Model.Bags.Ranked.window`.
-/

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

/-!
# SQLite's integer LIMIT and OFFSET

In SQLite, LIMIT and OFFSET are integers. A negative LIMIT means no limit, and a negative
OFFSET means no offset. The adapters {lit}`sqliteLimit` and {lit}`sqliteOffset` map them to the
arguments of {name}`Belay.Sqlite.Model.Bags.Ranked.window`. Each permitted window has the same number of rows, also when
its rows can differ ({lit}`card_window_sqlite`). Without ORDER BY, the rows of the window can be any
sub-bag of that size ({lit}`window_sqlite_ofBag_iff`).
-/

variable {α : Type}

/-- SQLite's LIMIT: a negative limit means no limit. For example, LIMIT -1 gives {lit}`none` and
LIMIT 5 gives {lit}`some 5`. -/
def sqliteLimit (limit : Int) : Option Nat := if limit < 0 then none else some limit.toNat

/-- SQLite's OFFSET: a negative offset means 0. For example, OFFSET -3 gives 0. -/
def sqliteOffset (offset : Int) : Nat := offset.toNat

/-- The number of rows that OFFSET {lit}`skip` and LIMIT {lit}`keep` take from {lit}`n` rows. -/
def sliceCount (skip : Nat) : Option Nat → Nat → Nat
  | none, n => n - skip
  | some k, n => min k (n - skip)

end Belay.Sqlite.Model.Bags
