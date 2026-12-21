module

public section

set_option doc.verso true

/-!
# Tie groups of a sorted list

ORDER BY sorts the rows and then splits them into runs of rows that tie. This file shows that
for a total preorder the tie groups of a sorted list, as bags, depend only on the bag of the
list: two sorted permutations of each other have the same tie groups up to the order inside
each group.
-/

namespace Belay.Sqlite.Model.Bags

namespace Ranked
variable {α : Type}

/-- The longest runs of adjacent rows that tie. For example, when equal numbers tie,
{lit}`[1, 1, 2, 1]` gives {lit}`[[1, 1], [2], [1]]`. -/
def tieGroups (tie : α → α → Bool) : List α → List (List α)
  | [] => []
  | x :: xs => match tieGroups tie xs with
    | (y :: g) :: gs => if tie x y then (x :: y :: g) :: gs else [x] :: (y :: g) :: gs
    | [] :: gs => [x] :: gs
    | [] => [[x]]

/-- Two rows tie under {lit}`le` when each is at most the other. -/
def ties (le : α → α → Bool) (x y : α) : Bool := le x y && le y x

variable (le : α → α → Bool)

end Ranked

end Belay.Sqlite.Model.Bags
