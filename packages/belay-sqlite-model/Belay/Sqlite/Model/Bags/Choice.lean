module

public import Belay.Sqlite.Model.Bags.Append
public import Belay.Sqlite.Model.Bags.ND
import Belay.Sqlite.Model.Bags.Arrange

public section

set_option doc.verso true

/-!
# LIMIT without ORDER BY

{lit}`Bag.take n b` keeps {lit}`n` rows of {lit}`b`. SQLite chooses which ones: the rows are the first {lit}`n`
of an arrangement. The rows can differ from one permitted bag to another, but each has the same
number of rows. A sub-bag of the right size is exactly a possible result ({lit}`take_iff`).
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type}

/-- LIMIT without ORDER BY: as many rows as the limit allows. SQLite chooses which ones. For
example, LIMIT 1 on the bag of {lit}`[a, b]` permits the bag of {lit}`[a]` and the bag of {lit}`[b]`. -/
def take (n : Nat) (b : Bag α) : ND (Bag α) := (fun l => ofList (l.take n)) <$> b.arrange

/-- A sub-bag: {lit}`c` is a sub-bag of {lit}`b` when {lit}`b` is the union of {lit}`c` and some bag {lit}`d`. -/
@[expose] def Sub (c b : Bag α) : Prop := ∃ d, b = c ++ d

/-- An aggregate that reads its rows in an order SQLite does not promise, as {lit}`group_concat`
without ORDER BY does. -/
def aggregate {β : Type} (f : List α → β) (b : Bag α) : ND β := f <$> b.arrange

end Bag

end Belay.Sqlite.Model.Bags
