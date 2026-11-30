import Belay.Sqlite.Model.Programs.Claims.OutputPermitsLaws
import Belay.Sqlite.Model.Schema.Dispatch.PossibleResultsExamples

set_option doc.verso true

/-! Examples of outputs as ranked results, each checked by the kernel: the canonical form that
{name}`Belay.Sqlite.Model.Output.ofResults` gives, the claims {lit}`returnsResult`,
{lit}`returnsBag` and {lit}`returnsLists` on rows and on choices, the lists that an output
permits ({name}`Belay.Sqlite.Model.Output.Permits`), with the lists that native SQLite gives for
probe P0 of the experiment for bag results, the equivalence of outputs, and an output
{name}`Belay.Sqlite.Model.Output.permitted`. -/

namespace Belay.Sqlite.Model.OutputPermitsExamples

open Belay.Sqlite.Model

/-- The rows 1 and 2 as one bag, the result of a query without {lit}`ORDER BY`. -/
def unordered : Output := Output.bag [[.integer 1], [.integer 2]]

/-- The rows 1 and 2 in this order, the result of {lit}`ORDER BY` the value. -/
def ordered : Output := Output.ordered [[.integer 1], [.integer 2]]

/-- A choice of one of the rows 1 and 2, the result of {lit}`LIMIT 1` without {lit}`ORDER BY`. -/
def choice : Output := .oneOf [orderedResult [[.integer 1]], orderedResult [[.integer 2]]]

-- The canonical form: a result counts once in any order of the rows of a group, an empty group
-- goes away, and a group of equal rows is the rows in order.
example : Output.ofResults [[Bags.Bag.ofList [[.integer 1], [.integer 2]]],
    [Bags.Bag.ofList [[.integer 2], [.integer 1]]]] = unordered := by decide +kernel
example : Output.ofResults [[Bags.Bag.ofList [], Bags.Bag.ofList [[.integer 1]]]] =
    Output.ordered [[.integer 1]] := by decide +kernel
example : Output.ofResults [[Bags.Bag.ofList [[.integer 1], [.integer 1]]]] =
    Output.ordered [[.integer 1], [.integer 1]] := by decide +kernel
-- Results in another order give the same choice.
example : Output.ofResults [orderedResult [[.integer 2]], orderedResult [[.integer 1]]] = choice := by decide +kernel

-- The bag permits both orders of the rows; the ordered rows and the choice permit fewer lists.
example : unordered.Permits [[.integer 1], [.integer 2]] ∧ unordered.Permits [[.integer 2], [.integer 1]] := by
  decide +kernel
example : ordered.Permits [[.integer 1], [.integer 2]] ∧ ¬ ordered.Permits [[.integer 2], [.integer 1]] := by
  decide +kernel
example : choice.Permits [[.integer 2]] ∧ ¬ choice.Permits [[.integer 1], [.integer 2]] := by decide +kernel
example : ¬ (Output.done 1).Permits [] ∧ ¬ (Output.error 19).Permits [] := by decide +kernel

-- The bag of the rows does not depend on their order; returnsResult reads the groups.
example : unordered.returnsBag [[.integer 2], [.integer 1]] ∧ ordered.returnsBag [[.integer 2], [.integer 1]] := by
  decide +kernel
example : unordered.returnsResult (·.length = 1) ∧ ordered.returnsResult (·.length = 2) := by decide +kernel
example : choice.returnsResult (·.toBag.card = 1) ∧ ¬ choice.returnsBag [[.integer 1]] := by decide +kernel
example : ¬ (Output.error 19).returnsBag [] ∧ ¬ (Output.oneOf []).returnsResult fun _ => True := by decide +kernel

-- Probe P0 on the guide's customers: native SQLite gives bob, ada without ORDER BY, which the bag
-- of the rows permits, and ada, bob for ORDER BY name, the one list that its output permits.
open PossibleResultsExamples Syntax Resolution.Examples in
example : (outputOf (customers ++ [selectT [name "name"]])).any (·.Permits [[textValue "bob"], [textValue "ada"]]) ∧
    (outputOf (customers ++ [selectT [name "name"] [ascending "name"]])).any
      (·.Permits [[textValue "ada"], [textValue "bob"]]) ∧
    ¬ (outputOf (customers ++ [selectT [name "name"] [ascending "name"]])).any
      (·.Permits [[textValue "bob"], [textValue "ada"]]) := by
  decide +kernel

-- returnsLists is decided through the orders of each group: each list that the bag permits has two
-- rows, the ordered rows permit only the list 1, 2, and the bag also permits 2, 1.
example : unordered.returnsLists (·.length = 2) := by decide +kernel
example : ordered.returnsLists (· = [[.integer 1], [.integer 2]]) := by decide +kernel
example : ¬ unordered.returnsLists (· = [[.integer 1], [.integer 2]]) := by decide +kernel

/-- The bag and the choices of its orders are equivalent outputs that are not equal
({name}`Output.equivalent_not_equal`). -/
example : (Output.rows [Bags.Bag.ofList [[.integer 1], [.integer 2]]]).Equivalent
    (.oneOf [orderedResult [[.integer 1], [.integer 2]], orderedResult [[.integer 2], [.integer 1]]]) :=
  Output.equivalent_not_equal.1

/-- The bag and the ordered rows are not equivalent: only the bag permits the list 2, 1. -/
example : ¬ unordered.Equivalent ordered := by
  rw [unordered, ordered, Output.bag, Output.ordered, Output.equivalent_rows_iff]
  decide +kernel

/-- One permitted result, the rows 1 and 2 as one bag, of a query whose results the model does
not list. -/
def permittedBag : Output := .permitted [Bags.Bag.ofList [[.integer 1], [.integer 2]]]

/-- The permitted result gives the lists that it permits, but no claim about each result holds,
and the output is equal to itself and not equivalent to itself. -/
example : permittedBag.Permits [[.integer 2], [.integer 1]] ∧
    ¬ permittedBag.returnsResult (fun _ => True) ∧ ¬ permittedBag.hasRows ∧
    ¬ permittedBag.hasNoRows ∧ permittedBag = permittedBag := by decide +kernel
example : ¬ permittedBag.Equivalent permittedBag := Output.not_equivalent_permitted _ _
example : permittedBag ≠ unordered := by decide +kernel

end Belay.Sqlite.Model.OutputPermitsExamples
