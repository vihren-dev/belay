module

public import Belay.Sqlite.Model.Bags.Exec
public import BelaySqliteDomain.Values.Core.RowOrder
public import BelaySqliteDomain.Values.Exec

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- The order of the rows of a result in the model: {lit}`a` can come before {lit}`b` when
{name}`compareRows` does not put {lit}`b` first. It is total, transitive and antisymmetric, so
each bag of rows has one sorted list ({name}`Bags.Bag.sample`). For example, the row
{lean}`[Value.integer 1]` comes before {lean}`[Value.integer 2]` and before
{lean}`[Value.integer 1, Value.null]`. Proof sketch: {name}`compareRows` is the lexicographic
comparison of {name}`compareNormal`, a transitive comparison with lawful equality, so its
{lit}`isLE` is total and transitive, and two rows that are each at most the other are equal. -/
def rowOrder : Bags.SortOrder (List Value) where
  le a b := (compareRows a b).isLE
  total := compareRows_total
  trans := compareRows_trans
  antisymm := compareRows_antisymm

/-- The equality of bags of rows, decided through their samples by {name}`rowOrder`
({name}`Bags.Bag.decEqBySample`). It has a higher priority than the decision through
permutations of the bag module, so instance search chooses it for the equality of two bags of
rows: the kernel sorts a list of each bag and compares the sorted lists. -/
instance (priority := high) rowBagDecEq : DecidableEq (Bags.Bag (List Value)) :=
  Bags.Bag.decEqBySample rowOrder

end Belay.Sqlite.Model.Resolved
