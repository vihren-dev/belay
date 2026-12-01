import Belay.Sqlite.Model.Queries.Steps.Finders.BlockFinderExamples

set_option doc.verso true

/-!
# Examples of the decoder of the columns of several groups

The kernel evaluates the search of the finder of {lit}`SELECT k, group_concat(x) FROM t GROUP BY k`
over two groups with the same values of {lit}`x`. The result shows {lit}`'a,b'` for the first group
and {lit}`'b,a'` for the second. Each result row can decode for each group, so the decoder reads
each result row in turn for each group, and a proposal reads the second result row for the second
group. Two more examples show that a change of a reader can reset a decoded column, and that one
proposal reads all decoded columns from the same result row.
-/

namespace Belay.Sqlite.Model.GroupFinderExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved
open Belay.Sqlite.Model.Certificates BlockCheckExamples BlockFinderExamples

/-- The rows of the first group: the key {lit}`1` with {lit}`'a'` and with {lit}`'b'`. -/
def groupOne : List (List Value) := [[.integer 1, text "a"], [.integer 1, text "b"]]

/-- The rows of the second group: the key {lit}`2` with {lit}`'a'` and with {lit}`'b'`. -/
def groupTwo : List (List Value) := [[.integer 2, text "a"], [.integer 2, text "b"]]

/-- {lit}`SELECT c0, group_concat(c1) GROUP BY c0` over the source rows. -/
def concatByKey : Query :=
  { block [.scalar (.column 0), .aggregate (.groupConcat (.column 1) none)] with
    groupBy := [(.column 0, .binary)] }

/-- The ranked result with the rows {lit}`(1, 'a,b')` and {lit}`(2, 'b,a')`, in one tie group. -/
def keyResult : Ranked (List Value) :=
  [Bag.ofList [[.integer 1, text "a,b"], [.integer 2, text "b,a"]]]

/-- The certificate whose second column reads the first group in its order and the second group
in reverse order. -/
def secondReversed : BlockCertificate :=
  { groups := [(groupOne, { columns := [(1, { rows := some groupOne })] }),
      (groupTwo, { columns := [(1, { rows := some groupTwo.reverse })] })] }

-- The first proposal reads the first result row for both groups and fails the check. The second
-- arranges the one tie group of the records in the other order, which the result cannot show.
-- The third reads the second result row for the second group, and passes.
example : (concatByKey.finderOn context).search Prod.fst sameCanon (groupOne ++ groupTwo)
    keyResult 3 = .found secondReversed := by decide +kernel

-- With the limit 2, the search stops before the third proposal.
example : (concatByKey.finderOn context).search Prod.fst sameCanon (groupOne ++ groupTwo)
    keyResult 2 = .stoppedAtLimit := by decide +kernel

-- A change of a reader also sets a decoded column: one choice gives the second column of the
-- second group the default order back after a proposal decodes the reverse order.
example : ((concatByKey.groupCandidates context groupTwo
    [[(1, { rows := some groupTwo.reverse })]]).map (·.columns.lookup 1)).contains (some {}) := by
  decide +kernel

/-- {lit}`SELECT group_concat(c1), group_concat(c1, '-')` over the source rows: two aggregate
columns that read the same rows. -/
def twoConcats : Query :=
  block [.aggregate (.groupConcat (.column 1) none),
    .aggregate (.groupConcat (.column 1) (some (.literal (text "-"))))]

-- Each proposal reads both columns from one result row: the first row gives the order of the
-- first group for the first column and the reverse order for the second column, and the second
-- row gives the other two orders. No proposal mixes the cells of the two rows.
example : twoConcats.decodedColumns context groupOne
    [[text "a,b", text "b-a"], [text "b,a", text "a-b"]] =
    [[(0, { rows := some groupOne }), (1, { rows := some groupOne.reverse })],
      [(0, { rows := some groupOne.reverse }), (1, { rows := some groupOne })]] := by
  decide +kernel

end Belay.Sqlite.Model.GroupFinderExamples
