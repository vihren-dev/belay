module

public import Belay.Sqlite.Model.Bags.Bag

public section

set_option doc.verso true

/-!
# A map that can drop rows

{lit}`Bag.filterMap f` maps each row with {lit}`f` and drops each row for which {lit}`f` gives
{lit}`none`. For example, HAVING gives an optional record for each group, and the result keeps the
records that are present. A map ({name}`Belay.Sqlite.Model.Bags.Bag.map`) and a filter
({name}`Belay.Sqlite.Model.Bags.Bag.filter`) are special cases ({lit}`filterMap_some`,
{lit}`filterMap_guard`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β γ : Type}

/-- The rows that {lit}`f` maps to a value, each replaced by its value. A row for which {lit}`f`
gives {lit}`none` is dropped. For example, {lit}`fun n => if n = 0 then none else some (n + 1)`
maps the bag of {lit}`[0, 1, 2]` to the bag of {lit}`[2, 3]`. For a plain map, use
{name}`map`. -/
def filterMap (f : α → Option β) : Bag α → Bag β :=
  Quotient.lift (fun l => ofList (l.filterMap f)) fun _ _ p => Quotient.sound (p.filterMap f)

end Bag

end Belay.Sqlite.Model.Bags
