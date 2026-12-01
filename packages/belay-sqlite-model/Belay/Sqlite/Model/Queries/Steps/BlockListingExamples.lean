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
- {lit}`SELECT sum(c0)`, {lit}`avg(c0)` and {lit}`total(c0)` over integers whose sums stay in the
  64-bit range in each order: the blocks are listable. {lit}`sum` over {lit}`MAX_INT, 1, -1`,
  {lit}`total` over the REAL values {lit}`0.1, 0.2, 0.3` and {lit}`avg` over {lit}`1, 2.5` are not.
  {lit}`total` over the equal REAL values {lit}`2.5, 2.5` is listable.
- A call that skips a row compares only the rows that it reads: {lit}`group_concat` over
  {lit}`NULL, 'a'`, {lit}`json_group_object` with the labels {lit}`NULL` and {lit}`'k'`, and
  {lit}`total` over {lit}`NULL, 2.5` are listable.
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
  (Query.mem_possibleResults_iff_blockStep rfl rfl (by decide +kernel) _).mp (by decide +kernel)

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

/-- One aggregate column {lit}`call` over all rows, without {lit}`GROUP BY`. -/
def oneCall (call : Aggregate) : Query :=
  { sources := [], filter := none, aggregate := true, groupBy := [],
    columns := [.aggregate call], names := ["a"], orderBy := [], offset := 0, limit := none }

/-- One row for each value, with the value in column 0. -/
def column (values : List Value) : List (List Value) := values.map fun value => [value]

/-- The rows {lit}`1`, {lit}`2` and {lit}`3`. -/
def small : List (List Value) := column [.integer 1, .integer 2, .integer 3]

/-- {lit}`sum`, {lit}`avg` and {lit}`total` over {lit}`1, 2, 3` are listable: each order gives the
exact sum 6. -/
example : (oneCall (.sum (.column 0))).listableOn context small = true ∧
    (oneCall (.avg (.column 0))).listableOn context small = true ∧
    (oneCall (.total (.column 0))).listableOn context small = true := by decide +kernel

/-- The rows {lit}`9223372036854775807`, {lit}`1` and {lit}`-1`. -/
def nearMax : List (List Value) :=
  column [.integer 9223372036854775807, .integer 1, .integer (-1)]

/-- {lit}`sum` over {lit}`MAX_INT, 1, -1` is not listable: the order {lit}`MAX_INT, 1, -1` fails,
and the order {lit}`MAX_INT, -1, 1` gives {lit}`MAX_INT`. -/
example : (oneCall (.sum (.column 0))).listableOn context nearMax = false := by decide +kernel

/-- {lit}`sum` over {lit}`MAX_INT, 1` is listable: each order fails, and the value is NULL. -/
example : (oneCall (.sum (.column 0))).listableOn context
    (column [.integer 9223372036854775807, .integer 1]) = true := by decide +kernel

/-- {lit}`total` over the REAL values {lit}`0.1, 0.2, 0.3` is not listable: the addition of doubles
is not associative, and the model has no law of it. -/
example : (oneCall (.total (.column 0))).listableOn context
    (column [.real 0x3FB999999999999A, .real 0x3FC999999999999A, .real 0x3FD3333333333333]) =
      false := by decide +kernel

/-- A REAL among integers: {lit}`avg` over {lit}`1, 2.5` is not listable. Equal REAL values are:
{lit}`total` over {lit}`2.5, 2.5`. -/
example : (oneCall (.avg (.column 0))).listableOn context
      (column [.integer 1, .real 0x4004000000000000]) = false ∧
    (oneCall (.total (.column 0))).listableOn context
      (column [.real 0x4004000000000000, .real 0x4004000000000000]) = true := by decide +kernel

/-- {lit}`group_concat` skips NULL, so over {lit}`NULL, 'a'` it reads one row, and the block is
listable. Over {lit}`'x', 'y'` it is not ({name}`named`). -/
example : (oneCall (.groupConcat (.column 0) none)).listableOn context
    (column [.null, text "a"]) = true := by decide +kernel

/-- {lit}`json_group_object` skips a row with a NULL label: over the rows {lit}`(NULL, 1)` and
{lit}`('k', 2)` it reads one row, and the block is listable. -/
example : (oneCall (.jsonGroupObject (.column 0) (.column 1) false)).listableOn context
    [[.null, .integer 1], [text "k", .integer 2]] = true := by decide +kernel

/-- {lit}`sum`, {lit}`avg` and {lit}`total` skip NULL: over {lit}`NULL, 2.5` each reads one
REAL, and each block is listable. -/
example : (oneCall (.sum (.column 0))).listableOn context
      (column [.null, .real 0x4004000000000000]) = true ∧
    (oneCall (.avg (.column 0))).listableOn context
      (column [.null, .real 0x4004000000000000]) = true ∧
    (oneCall (.total (.column 0))).listableOn context
      (column [.null, .real 0x4004000000000000]) = true := by decide +kernel

end Belay.Sqlite.Model.BlockListingExamples
