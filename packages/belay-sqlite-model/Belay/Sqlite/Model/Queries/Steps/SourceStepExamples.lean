import Belay.Sqlite.Model.Queries.Steps.SourceSteps

set_option doc.verso true

/-!
# Examples of the source steps

The kernel compares the bags of joined rows for two orders of the inputs. A join gives other
lists for other orders, but the same bag.
-/

namespace Belay.Sqlite.Model.SourceStepExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved

/-- The condition {lit}`left.a = right.a` over a joined row of two cells. -/
def equal : Option Expr := some (.compare .eq none (.column 0) (.column 1))

/-- A join of the kind {lit}`kind` with the condition {name}`equal`. -/
def joinOf (kind : JoinKind) : QuerySource := { kind, source := .table 1, condition := equal }

/-- The left rows 1, 2, 3 in two orders. -/
def leftRows : List (List Value) := [[.integer 1], [.integer 2], [.integer 3]]

/-- The left rows in another order. -/
def leftRows' : List (List Value) := [[.integer 3], [.integer 1], [.integer 2]]

/-- The candidate rows 1, 1, 4 in two orders. -/
def rightRows : List (List Value) := [[.integer 1], [.integer 4], [.integer 1]]

/-- The candidate rows in another order. -/
def rightRows' : List (List Value) := [[.integer 4], [.integer 1], [.integer 1]]

/-- A left join gives other lists for the two orders. -/
example : joinRows (.plain 0) 1 leftRows (joinOf .left) 1 rightRows ≠
    joinRows (.plain 0) 1 leftRows' (joinOf .left) 1 rightRows' := by decide +kernel

/-- But the bags of the two lists are equal. -/
example : Bag.ofList (joinRows (.plain 0) 1 leftRows (joinOf .left) 1 rightRows) =
    Bag.ofList (joinRows (.plain 0) 1 leftRows' (joinOf .left) 1 rightRows') := by decide +kernel

/-- A full join over the two orders: the same bag, also with the unmatched right row 4. -/
example : Bag.ofList (joinRows (.plain 0) 1 leftRows (joinOf .full) 1 rightRows) =
    Bag.ofList (joinRows (.plain 0) 1 leftRows' (joinOf .full) 1 rightRows') := by decide +kernel

/-- The full join gives exactly two rows {lit}`(1, 1)` and one row each of {lit}`(2, NULL)`,
{lit}`(3, NULL)` and {lit}`(NULL, 4)`: the unmatched right row 4 gets a NULL left cell. -/
example : Bag.ofList (joinRows (.plain 0) 1 leftRows (joinOf .full) 1 rightRows) =
    Bag.ofList [[.integer 1, .integer 1], [.integer 1, .integer 1], [.integer 2, .null],
      [.integer 3, .null], [.null, .integer 4]] := by decide +kernel

/-- The bag of a left join is the bag that {lit}`joinRowsBag` gives: the left row 1 pairs with two
right rows 1, and the rows 2 and 3 get NULL. -/
example :
    joinRowsBag (.plain 0) 1 (Bag.ofList leftRows) (joinOf .left) 1 (Bag.ofList rightRows) [] =
    Bag.ofList [[.integer 2, .null], [.integer 1, .integer 1], [.integer 1, .integer 1],
      [.integer 3, .null]] := by
  rw [← ofList_joinRows]
  decide +kernel

/-- The inner joins of the two orders of the inputs give two lists that are permutations of each
other; {name}`joinRows_perm` proves it from the permutations of the inputs. -/
example : (joinRows (.plain 0) 1 leftRows (joinOf .inner) 1 rightRows []).Perm
    (joinRows (.plain 0) 1 leftRows' (joinOf .inner) 1 rightRows' []) :=
  joinRows_perm _ _ _ _ _ (by decide +kernel) (by decide +kernel)

end Belay.Sqlite.Model.SourceStepExamples
