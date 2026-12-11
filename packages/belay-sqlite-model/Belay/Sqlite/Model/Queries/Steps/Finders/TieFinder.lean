import Belay.Sqlite.Model.Queries.Evaluation.BlockCertificate
import Belay.Sqlite.Model.Bags.SubBagsLaws
import Belay.Sqlite.Model.Bags.WindowListsLaws
import Belay.Sqlite.Model.Certificates.FinderProposals

set_option doc.verso true

/-!
# Finders of the arrangements of the tie groups that the window cuts

The window of {lit}`OFFSET` and {lit}`LIMIT` takes a part of at most two tie groups of the sorted
records: the group in which the offset ends and the group in which the limit ends. The result
shows only which records of such a group the window takes, as a bag; the order of the other tie
groups is not visible. So the finders propose an arrangement only for these cut groups
({lit}`windowCuts`): each choice of the records that the window takes from each cut group, for
both cut groups together ({lit}`cutTieCandidates`), and the choice that the result rows show
({lit}`decodedCutTies`). These functions have no law: the Level 1 check checks each certificate
that they help to make.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each group of {lit}`groups`, in order, the group with the number of its rows that the
window of {lit}`OFFSET` {lit}`skip` and {lit}`LIMIT` {lit}`keep` skips before it takes rows of
the group, and the number of rows that it takes, as {name}`Ranked.windowLists` cuts the groups. A
group is cut when the window takes some of its rows, but not all. For example, {lit}`OFFSET 1`
and {lit}`LIMIT 2` over groups of two rows give {lit}`(1, 1)`, {lit}`(0, 1)` and {lit}`(0, 0)`
for three groups. -/
def windowCuts {α : Type} : Nat → Option Nat → List (List α) → List (List α × Nat × Nat)
  | _, _, [] => []
  | skip, keep, group :: groups =>
    let before := min skip group.length
    let taken := match keep with
      | none => group.length - before
      | some count => min count (group.length - before)
    (group, before, taken) :: windowCuts (skip - before) (keep.map (· - taken)) groups

/-- The arrangement of the group {lit}`group` in which the window, which skips {lit}`before` rows
of the group, takes the rows {lit}`taken`, a sublist of the group: the other rows in their order,
with {lit}`taken` inserted after the first {lit}`before` of them. -/
def arrangeTaken {α : Type} [BEq α] (group taken : List α) (before : Nat) : List α :=
  let others := taken.foldl List.erase group
  others.take before ++ taken ++ others.drop before

/-- The entries of the tie arrangement to try for one group of {name}`windowCuts`: none, the
default order, then for a cut group the arrangement of each other choice of the rows that the
window takes ({name}`Proposals.sublistsOfLength`, without the choices that are equal to an
earlier one or have the rows that it takes in the default order). A group that the window does
not cut gets only none. The entries are lazy: each is made only when it is read. -/
def cutGroupEntries {α : Type} [BEq α] : List α × Nat × Nat → Proposals (Option (List α))
  | (group, before, taken) =>
    if 0 < taken && taken < group.length then
      let default := (group.drop before).take taken
      .cons none fun _ => ((((Proposals.sublistsOfLength taken group).eraseDupsFrom []).filter
        (!·.isPerm default)).map fun chosen => some (arrangeTaken group chosen before))
    else .ofList [none]

/-- The tie arrangements to try for the sorted tie groups {lit}`groups` under {lit}`OFFSET`
{lit}`skip` and {lit}`LIMIT` {lit}`keep`: each product of one entry of each cut group
({name}`cutGroupEntries`), both cut groups together. The first is {lean}`([] : List (List α))`,
the default order. The list is lazy: a search that reads only the first arrangements does not
make the others. The number is the product of the numbers of the choices of the rows that the
window takes from each cut group: for each cut group at most the binomial coefficient of its rows
and the rows that the window takes. Equal rows can make it less: choices that are the same list,
and choices that are a permutation of the default choice, count once. Two other choices with
the same rows in another order count twice. A group that the window does not cut adds no
choice. -/
def cutTieCandidates {α : Type} [BEq α] (skip : Nat) (keep : Option Nat) (groups : List (List α)) :
    Proposals (List (List α)) :=
  (Proposals.cartesian ((windowCuts skip keep groups).map cutGroupEntries)).map (·.filterMap id)

/-- The tie arrangement that the result rows {lit}`shown` give for the sorted tie groups
{lit}`groups` under {lit}`OFFSET` {lit}`skip` and {lit}`LIMIT` {lit}`keep`, with the result row
{lit}`row r` of each record {lit}`r`. It removes from {lit}`shown` the result rows of the groups
that the window takes fully, then takes for each cut group, in order, its first records whose
result rows are in the rest of {lit}`shown`, each time without that row. It gives one entry for
each cut group whose taken records differ from the default, and
{lean}`(none : Option (List (List α)))` when a cut group gets too few records. Its cost grows
with the number of records times the number of result rows. When a result row can come from both
cut groups, it can take the row for the wrong group; the candidates
({name}`cutTieCandidates`) cover that case. -/
def decodedCutTies {α β : Type} [BEq α] [BEq β] (row : α → β) (skip : Nat) (keep : Option Nat)
    (groups : List (List α)) (shown : List β) : Option (List (List α)) := do
  let cuts := windowCuts skip keep groups
  let rest := (cuts.filter fun (group, _, taken) => taken == group.length).foldl
    (fun rest (group, _, _) => group.foldl (fun rest record => rest.erase (row record)) rest) shown
  let picks := cuts.filter fun (group, _, taken) => 0 < taken && taken < group.length
  let (_, entries) ← picks.foldlM (init := (rest, [])) fun (rest, entries) (group, before, taken) =>
    let (rest, chosen) := group.foldl (init := (rest, [])) fun (rest, chosen) record =>
      if chosen.length < taken && rest.contains (row record) then
        (rest.erase (row record), chosen ++ [record])
      else (rest, chosen)
    if chosen.length < taken then none
    else if chosen.isPerm ((group.drop before).take taken) then some (rest, entries)
    else some (rest, entries ++ [arrangeTaken group chosen before])
  some entries

end Belay.Sqlite.Model.Resolved
