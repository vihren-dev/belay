module

public import Belay.Sqlite.Model.Bags.Bag
import Belay.Sqlite.Model.Bags.Distinct -- shake: keep (Verso reference to Bag.distinct)

public section

set_option doc.verso true

/-!
# The results of DISTINCT on a list

A model that reads its rows as a list lists the results of
{name}`Belay.Sqlite.Model.Bags.Bag.distinct` with {lit}`distinctResults`: one row of the class of
the first row, then the picks of the rows of the other classes. The law needs a collation that
is an equivalence on the rows.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type} (same : α → α → Bool)

/-- The picks of the rows {lit}`l` under {lit}`same`, for at most {lit}`fuel` rows: each row {lit}`y` of
the class of the first row {lit}`x`, followed by each pick of the rows that are not the same as
{lit}`x`. The fuel makes the recursion structural, so the kernel can evaluate it. For example,
with the equality of the first letter, the picks of {lit}`[ab, ac, b]` are {lit}`[ab, b]` and
{lit}`[ac, b]`. -/
def picksWithin : Nat → List α → List (List α)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, x :: xs =>
    (x :: xs.filter (same x)).flatMap fun y =>
      (picksWithin fuel (xs.filter fun z => !same x z)).map (y :: ·)

/-- The bags of the picks of {lit}`l` under {lit}`same`, each once. When {lit}`same` is an equivalence on
the rows of {lit}`l` (reflexive, symmetric and transitive), these are the results of DISTINCT under
{lit}`same` on the bag of the rows of {lit}`l` ({lit}`mem_distinctResults`). For another {lit}`same`, the
list can miss results that other arrangements of the rows give. Without a collation, use
{lit}`(· == ·)` of a type whose {lit}`==` is lawful: each class then has equal rows, and the one
result is the bag of the rows without duplicates. -/
def distinctResults [DecidableEq (Bag α)] (l : List α) : List (Bag α) :=
  ((picksWithin same l.length l).map ofList).eraseDups

end Bag

end Belay.Sqlite.Model.Bags
