module

public import Belay.Sqlite.Model.Bags.Bag
public import Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Bag

public section

set_option doc.verso true

/-!
# Arrangements of a bag

SQLite produces the rows of a bag in some order that it does not promise. {lit}`Bag.arrange b`
is the set of these orders. It is the one source of nondeterminism in this model: LIMIT
without ORDER BY, DISTINCT under a collation and order-sensitive aggregates are list
functions applied to an arrangement.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β : Type}

/-- The lists in which SQLite may produce the bag: the one source of nondeterminism. For
example, the bag of {lit}`[1, 2]` permits {lit}`[1, 2]` and {lit}`[2, 1]`. -/
def arrange (b : Bag α) : ND (List α) := fun l => ofList l = b

/-- For each bag {lit}`b` and list {lit}`l`: {lit}`l` is an arrangement of {lit}`b` if and only if the bag of {lit}`l`
is {lit}`b`.
Proof sketch: by the definition of {name}`Bag.arrange`. -/
@[simp] theorem arrange_apply (b : Bag α) (l : List α) : b.arrange l ↔ ofList l = b := by rfl

/-- For all lists {lit}`l` and {lit}`m`: {lit}`m` is an arrangement of the bag of {lit}`l` if and only if {lit}`m` is
a permutation of {lit}`l`.
Proof sketch: {name}`ofList_eq_iff`. -/
theorem arrange_ofList_iff {l m : List α} : (ofList l).arrange m ↔ m.Perm l :=
  ofList_eq_iff

end Bag

end Belay.Sqlite.Model.Bags
