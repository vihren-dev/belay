module

public import Belay.Sqlite.Model.Bags.Bag
public import Belay.Sqlite.Model.Bags.ND
import Belay.Sqlite.Model.Bags.Arrange

public section

set_option doc.verso true

/-!
# DISTINCT under a collation

DISTINCT keeps one row of each class of rows that a collation calls the same. When a class
holds different rows, for example 'a' and 'A' under NOCASE, the row that SQLite keeps depends
on the order of the rows. When the collation identifies only equal rows, DISTINCT is
deterministic.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type}

/-- One step of {lit}`firstOfEach`: keep {lit}`x` when no kept row is in the class of {lit}`x`. -/
def keepFirst (same : α → α → Bool) (kept : List α) (x : α) : List α :=
  if kept.any (same · x) then kept else kept ++ [x]

/-- One row of each class under {lit}`same`, in arrangement order: the first row of each class. -/
def firstOfEach (same : α → α → Bool) (l : List α) : List α :=
  l.foldl (keepFirst same) []

/-- DISTINCT under a collation: one row of each class. Which row SQLite keeps depends on the
arrangement that its plan produces. For example, under NOCASE the bag of {lit}`['a', 'A']`
gives the bag of {lit}`['a']` or the bag of {lit}`['A']`. Without a collation, use {lit}`(· == ·)`. -/
def distinct (same : α → α → Bool) (b : Bag α) : ND (Bag α) :=
  (fun l => ofList (firstOfEach same l)) <$> b.arrange

end Bag

end Belay.Sqlite.Model.Bags
