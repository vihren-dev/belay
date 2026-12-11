module

public import Belay.Sqlite.Model.Bags.Ranked
public import Belay.Sqlite.Model.Bags.Sample
import all Belay.Sqlite.Model.Bags.Arrange
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Sample

public section

set_option doc.verso true

/-!
# The sample of ranked rows

The groups of ranked rows in order, each group as its sample ({name}`Belay.Sqlite.Model.Bags.Bag.sample`),
are one list that the ranked rows permit. So a program can read this list as the rows that SQLite
gives.
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- For each sort order {lit}`o` and ranked rows {lit}`r`: {lit}`r` permits the list of the
samples of its groups in order ({name}`Ranked.arrange`). For example, {lit}`[{2, 1}, {3}]` permits
{lit}`[1, 2, 3]`. Proof sketch: induction on {lit}`r`; the bag of the sample of a group is the
group ({name}`Bag.ofList_sample`). -/
theorem arrange_flatMap_sample (o : SortOrder α) (r : Ranked α) : r.arrange (r.flatMap (·.sample o)) := by
  induction r with
  | nil => rfl
  | cons g gs ih => exact ⟨g.sample o, Bag.ofList_sample o g, _, ih, rfl⟩

end Ranked

end Belay.Sqlite.Model.Bags
