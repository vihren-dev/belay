module

public import Belay.Sqlite.Model.Bags.Ranked
import Belay.Sqlite.Model.Bags.TieGroups

public section

set_option doc.verso true

/-!
# ORDER BY

{lit}`rank le b` sorts an arrangement of {lit}`b` with a stable merge sort and splits the result into
tie groups. For a total preorder the result does not depend on the arrangement
({lit}`rank_deterministic`). Without ORDER BY every pair of rows ties, and the rows form one
group ({lit}`observe_rank_trivial`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type} (le : α → α → Bool)

/-- ORDER BY with a total preorder {lit}`le`: a stable sort of an arrangement, split into tie
groups. For example, ORDER BY the first component on the bag of {lit}`[(2, a), (1, b), (2, c)]`
gives {lit}`[{(1, b)}, {(2, a), (2, c)}]`. Without ORDER BY, use {lit}`fun _ _ => true`: every
pair of rows ties and the bag is one group. -/
def rank (b : Bag α) : ND (Ranked α) :=
  (fun l => (tieGroups (ties le) (l.mergeSort le)).map Bag.ofList) <$> b.arrange

end Ranked

end Belay.Sqlite.Model.Bags
