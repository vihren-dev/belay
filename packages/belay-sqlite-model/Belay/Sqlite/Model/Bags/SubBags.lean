module

public import Belay.Sqlite.Model.Bags.Bag
import Belay.Sqlite.Model.Bags.Choice -- shake: keep (Verso reference to Bag.take)

public section

set_option doc.verso true

/-!
# The results of LIMIT on a list

{name}`Belay.Sqlite.Model.Bags.Bag.take` gives the meaning of LIMIT on a bag. A model that reads
its rows as a list lists the same results with {lit}`subBagsOf`: the bags of the sublists of the
right length, each bag once.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type}

/-- The sublists of {lit}`l` with {lit}`k` rows, each with its rows in the order of {lit}`l`. For
example, the sublists of {lit}`[a, b, c]` with two rows are {lit}`[a, b]`, {lit}`[a, c]` and
{lit}`[b, c]`. When {lit}`k` is more than the length of {lit}`l`, the result is empty. At each
row, the guard skips the branch without the row when the rest of the list has fewer than
{lit}`k` rows, so it skips each branch that leaves out a row that a sublist needs. Thus, when
{lit}`k` is at most the length of {lit}`l`, each branch ends in a sublist with {lit}`k` rows, and
the kernel takes a number of steps that grows with the number of these sublists and the length of
{lit}`l`, not with the number of all subsets of {lit}`l`. For example, {lit}`l` has one sublist
with all its rows, and the guard skips each branch that leaves out a row. -/
def sublistsOfLength : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (sublistsOfLength k xs).map (x :: ·) ++ if xs.length ≤ k then [] else sublistsOfLength (k + 1) xs

/-- The results of LIMIT {lit}`n` on the bag of the rows of {lit}`l`, each once: the bags of the
sublists of {lit}`l` with {lit}`min n l.length` rows. For example, LIMIT 1 on the rows
{lit}`[a, a, b]` gives the bags of {lit}`[a]` and {lit}`[b]`. The order of the results follows
the order of {lit}`l`. The decision of equality of bags removes the repeated results. -/
def subBagsOf [DecidableEq (Bag α)] (n : Nat) (l : List α) : List (Bag α) :=
  ((sublistsOfLength (min n l.length) l).map ofList).eraseDups

end Bag

end Belay.Sqlite.Model.Bags
