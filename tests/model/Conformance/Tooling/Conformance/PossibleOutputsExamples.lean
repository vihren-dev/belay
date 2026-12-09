import VerifierConformance.Tooling.Conformance.PossibleOutputs

set_option doc.verso true

/-! Examples of the comparison of the rows that SQLite gave with the model's ranked results
({name}`Belay.Sqlite.Model.Conformance.NativeOutput.fits`, ADR 0034, D5), checked by the kernel
when the package builds. They check that the rows of a tie group fit in each order, that a list
that no result permits does not fit, and that each result of a choice is a candidate. -/

namespace Belay.Sqlite.Model.Conformance.PossibleOutputsExamples

open Belay.Sqlite.Model

/-- The native output of a query with one column {lit}`a` and the rows of the integers. -/
def nativeOf (values : List Int) : NativeOutput :=
  { result := { columns := ["a"], rows := values.map fun value => [.integer value], changes := none } }

/-- The bag of the rows of the integers, each a row of one column. -/
def bagOf (values : List Int) : Bags.Bag ResultRow :=
  Bags.Bag.ofList (values.map fun value => [.integer value])

/-- The one result of {lit}`ORDER BY p` over rows whose values 1 and 2 tie and whose value 3
comes last: the group of 1 and 2, then the group of 3. -/
def tied : Bags.Ranked ResultRow := [bagOf [1, 2], bagOf [3]]

-- The rows of the tie group fit in the order of the sample and in the other order.
example : (nativeOf [1, 2, 3]).fits (some [tied]) = true := by decide +kernel
example : (nativeOf [2, 1, 3]).fits (some [tied]) = true := by decide +kernel

-- No result permits a row of the later group before the tie group, a missing row or an extra row.
example : (nativeOf [3, 1, 2]).fits (some [tied]) = false := by decide +kernel
example : (nativeOf [1, 3]).fits (some [tied]) = false := by decide +kernel
example : (nativeOf [1, 2, 3, 3]).fits (some [tied]) = false := by decide +kernel

-- A LIMIT 1 that cuts the tie group gives two results: the row of each one fits, and the row
-- of the later group does not.
example : (nativeOf [2]).fits (some [[bagOf [1]], [bagOf [2]]]) = true := by decide +kernel
example : (nativeOf [3]).fits (some [[bagOf [1]], [bagOf [2]]]) = false := by decide +kernel

-- A statement for which the model gives no results fits every native output.
example : (nativeOf [3, 1, 2]).fits none = true := by decide +kernel

end Belay.Sqlite.Model.Conformance.PossibleOutputsExamples
