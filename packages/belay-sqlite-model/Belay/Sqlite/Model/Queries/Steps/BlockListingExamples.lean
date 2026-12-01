import Belay.Sqlite.Model.Queries.Steps.BlockListing

set_option doc.verso true

/-!
# Examples of listable query blocks

The kernel checks two queries without {lit}`FROM` sources. The first example applies the listing
law ({lit}`Query.mem_possibleResults_iff_blockStep`); the second example shows a query whose
listability premise is false.

- {lit}`SELECT c0 ORDER BY c1 LIMIT 1` over the rows {lit}`(1, 0)` and {lit}`(2, 0)`: the two
  rows tie in the order, and {lit}`LIMIT 1` cuts the tie. The block is listable, the evaluator
  lists two results, and the law gives that the meaning permits each of them.
- {lit}`SELECT group_concat(c0)` over the rows {lit}`'x'` and {lit}`'y'`: the result depends on
  the order of the rows in the bag, so the block is not listable, and the law does not apply.
-/

namespace Belay.Sqlite.Model.BlockListingExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved

/-- The TEXT value of a string. -/
def text (string : String) : Value := .text string.toUTF8.toList

/-- The context of the examples: no parameter and no subquery. -/
def context : EvalContext := .plain 0

/-- {lit}`SELECT c0 ORDER BY c1 LIMIT 1`, without {lit}`FROM` sources and without {lit}`WHERE`. -/
def tieCut : Query :=
  { sources := [], filter := none, aggregate := false, groupBy := [],
    columns := [.scalar (.column 0)], names := ["c"],
    orderBy := [{ key := .expression (.column 1) }], offset := 0, limit := some 1 }

/-- The source rows {lit}`(1, 0)` and {lit}`(2, 0)`: they tie in the order of {name}`tieCut`. -/
def tied : List (List Value) := [[.integer 1, .integer 0], [.integer 2, .integer 0]]

/-- The block of {name}`tieCut` is listable on {name}`tied`, but its certainty test
({name}`Query.blockTest`) is false: the window cuts the tie. -/
example : tieCut.listableOn context tied = true ∧
    (tieCut.blockTest context).test tied = false := by decide +kernel

/-- The evaluator lists two results: the row {lit}`1` and the row {lit}`2`. -/
example : tieCut.possibleResults context tied =
    [[Bag.ofList [[.integer 1]]], [Bag.ofList [[.integer 2]]]] := by decide +kernel

/-- By the listing law, the meaning permits a result whose canonical form is the row {lit}`2`,
which is not the sample of the evaluator. -/
example : ∃ permitted, (tieCut.blockStep context).meaning (Bag.ofList tied) permitted ∧
    permitted.canon = [Bag.ofList [[.integer 2]]] :=
  (Query.mem_possibleResults_iff_blockStep rfl (by decide +kernel) _).mp (by decide +kernel)

/-- {lit}`SELECT group_concat(c0)`: one aggregate row over all rows, without {lit}`GROUP BY`. -/
def concatenated : Query :=
  { sources := [], filter := none, aggregate := true, groupBy := [],
    columns := [.aggregate (.groupConcat (.column 0) none)], names := ["g"],
    orderBy := [], offset := 0, limit := none }

/-- The source rows {lit}`'x'` and {lit}`'y'`. -/
def named : List (List Value) := [[text "x"], [text "y"]]

/-- The block of {name}`concatenated` is not listable on {name}`named`: the concatenation
depends on the order of the rows. -/
example : concatenated.listableOn context named = false := by decide +kernel

end Belay.Sqlite.Model.BlockListingExamples
