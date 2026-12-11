module

public section

set_option doc.verso true

/-!
# Groups arranged by a list of arrangements

A certificate can hold arrangements of some groups as a list without positions: each entry
replaces the group of which it is a permutation ({lit}`Ranked.arrangeGroups`). When the groups are
apart (no two groups share a row) and not empty, the entries name their groups exactly: the list
of one arrangement for each group, in order, gives back these arrangements
({lit}`arrangeGroups_self`), and entries that are no permutation of a group change nothing
({lit}`arrangeGroups_filter`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type} [BEq α]

/-- Each group of {lit}`groups` replaced by the first entry of {lit}`arrangements` that is a
permutation of it ({name}`List.isPerm`), or kept when no entry is. For example, the entries
{lit}`[[2, 1]]` arrange the groups {lit}`[[1, 2], [3]]` as {lit}`[[2, 1], [3]]`. Without entries,
use {lit}`[]`: the groups stay as they are. -/
def arrangeGroups (arrangements groups : List (List α)) : List (List α) :=
  groups.map fun group => (arrangements.find? (·.isPerm group)).getD group
