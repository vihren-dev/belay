module

public import Belay.Sqlite.Model.Bags.Sample
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Sample

public section

set_option doc.verso true

/-! Laws for stable sorting, canonical sampling, and sample-based bag equality. -/

namespace Belay.Sqlite.Model.Bags

variable {α : Type}

namespace Bag

/-- For each sort order {lit}`o` and list {lit}`l`: the sample of the bag of {lit}`l` is the sort of {lit}`l`. -/
@[simp] theorem sample_ofList (o : SortOrder α) (l : List α) :
    (ofList l).sample o = stableSort o.le l := by rfl

end Bag

end Belay.Sqlite.Model.Bags
