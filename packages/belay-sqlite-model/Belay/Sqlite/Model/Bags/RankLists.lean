module

import Belay.Sqlite.Model.Bags.Rank -- shake: keep (Verso reference to Ranked.rank)
import Belay.Sqlite.Model.Bags.Sample
import Belay.Sqlite.Model.Bags.TieGroups

public section

set_option doc.verso true

/-!
# The tie groups of a list

{name}`Belay.Sqlite.Model.Bags.Ranked.rank` gives the meaning of ORDER BY on a bag. A model
that reads its rows as a list computes the same ranking with {lit}`rankLists`: the insertion
sort of the list, split into tie groups. The insertion sort uses only structural recursion, so the kernel can evaluate it.
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type} (le : α → α → Bool)

/-- The tie groups of the rows of {lit}`l` by {lit}`le`, each as a list: the insertion sort of
{lit}`l`, split into runs of rows that tie. For example, by the order of the first component,
the rows {lit}`[(2, a), (1, b), (2, c)]` give the groups {lit}`[[(1, b)], [(2, a), (2, c)]]`.
Without ORDER BY, use {lit}`fun _ _ => true`: every pair of rows ties, and the rows of a list
with rows are one group. -/
def rankLists (l : List α) : List (List α) := tieGroups (ties le) (stableSort le l)

end Ranked

end Belay.Sqlite.Model.Bags
