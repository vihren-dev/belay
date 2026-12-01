import Belay

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! The rules of {lit}`sql_select` over the meaning of a query block ({lit}`Query.meaningOn`): the
procedure applies them to a hypothesis of a permitted result without a hint, one goal for each
group of phases (aggregate, project, order and window), over every list of source rows. The
aggregate block {lit}`concatOrdered` is not listable: {lit}`group_concat` gives a value for each
arrangement of the group. -/

namespace SelectMeaningCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved

/-- The context of the cases: no parameter and no subquery. -/
def context : EvalContext := .plain 0

/-- {lit}`SELECT group_concat(c0) ORDER BY 1`, without {lit}`GROUP BY` and {lit}`FROM` sources. -/
def concatOrdered : Query :=
  { sources := [], filter := none, aggregate := true, groupBy := [],
    columns := [.aggregate (.groupConcat (.column 0) none)], names := ["g"],
    orderBy := [{ key := .output 0 }], offset := 0, limit := none }

/-- The block {name}`concatOrdered` is not listable on the rows {lit}`'x'` and {lit}`'y'`. -/
theorem concatOrdered_not_listable :
    concatOrdered.listableOn context [[.text "x".toUTF8.toList], [.text "y".toUTF8.toList]] =
      false := by
  decide +kernel

/-- Aggregate phase: for every source rows, each list of each result that the meaning of
{name}`concatOrdered` permits has one row. -/
theorem concat_one_row (rows : List (List Value)) (result : Ranked (List Value))
    (permitted : concatOrdered.meaningOn context (Bag.ofList rows) result)
    (L : List (List Value)) (arranged : result.arrange L) : L.length = 1 := by
  sql_select

/-- Aggregate phase, for two results: for every source rows, each two lists of two results that
the meaning of {name}`concatOrdered` permits have the same number of rows. The procedure applies
each rule to each of the two results. -/
theorem concat_same_length (rows : List (List Value)) (first second : Ranked (List Value))
    (firstPermitted : concatOrdered.meaningOn context (Bag.ofList rows) first)
    (secondPermitted : concatOrdered.meaningOn context (Bag.ofList rows) second)
    (firstList secondList : List (List Value)) (firstArranged : first.arrange firstList)
    (secondArranged : second.arrange secondList) : firstList.length = secondList.length := by
  sql_select

/-- Aggregate phase, for two results whose hypotheses have the same names: as
{name}`concat_same_length`, with the names of the first result, its hypothesis and its list
shadowed by the names of the second. -/
theorem concat_same_length_shadowed (rows : List (List Value)) (result : Ranked (List Value))
    (permitted : concatOrdered.meaningOn context (Bag.ofList rows) result)
    (L : List (List Value)) (arranged : result.arrange L) (first : Nat) (_ : L.length = first)
    (result : Ranked (List Value))
    (permitted : concatOrdered.meaningOn context (Bag.ofList rows) result)
    (L : List (List Value)) (arranged : result.arrange L) : L.length = first := by
  sql_select

/-- Aggregate phase, a goal about the result with no list: for every source rows, each result that
the meaning of {name}`concatOrdered` permits has one tie group. The procedure does not close the
goal without a hint, because {name}`Query.mem_meaningOn_ungrouped` is not a registered rule; with
the law as a hint it closes the goal. -/
theorem concat_one_group (rows : List (List Value)) (result : Ranked (List Value))
    (permitted : concatOrdered.meaningOn context (Bag.ofList rows) result) :
    result.length = 1 := by
  fail_if_success (solve | sql_select)
  sql_select [Query.mem_meaningOn_ungrouped]

/-- Project phase: for every source rows, each row of each result that the meaning of
{lit}`SELECT c0 WHERE c0 IS NOT NULL` permits, without {lit}`FROM` sources and with the
{lit}`INTEGER` affinity of the column, has a first cell that is not NULL. The hypothesis states the query as its fields, as the execution rule of a run gives
it, so that the procedure reads the condition. -/
theorem present_not_null (rows : List (List Value)) (result : Ranked (List Value))
    (permitted : Query.meaningOn context
      { sources := [],
        filter := some (.compare .isNot (some .integer) (.column 0) (.literal .null) .binary),
        aggregate := false, groupBy := [], columns := [.scalar (.column 0)], names := ["c"],
        orderBy := [], offset := 0, limit := none }
      (Bag.ofList rows) result)
    (row : List Value) (inResult : row ∈ result.toBag) : NotNullCells [true] row := by
  sql_select

/-- Order phase: for every source rows, each list of each result that the meaning of
{lit}`SELECT c0 ORDER BY 1` permits, without {lit}`FROM` sources, is the first cells of a
permutation of the rows in which the first cell of each row is at most the first cell of each later
row under {lit}`BINARY`. -/
theorem first_sorted (rows : List (List Value)) (result : Ranked (List Value))
    (permitted : Query.meaningOn context
      { sources := [], filter := none, aggregate := false, groupBy := [],
        columns := [.scalar (.column 0)], names := ["c"], orderBy := [{ key := .output 0 }],
        offset := 0, limit := none }
      (Bag.ofList rows) result)
    (L : List (List Value)) (arranged : result.arrange L) :
    ∃ sorted : List (List Value), sorted.Perm rows ∧
      sorted.Pairwise (fun a b =>
        (Collation.binary.compare (a[0]?.getD .null) (b[0]?.getD .null)).isLE) ∧
      L = sorted.map fun row => [row[0]?.getD .null] := by
  sql_select

/-- {lit}`SELECT c0 LIMIT 1`, without {lit}`FROM` sources. -/
def firstOne : Query :=
  { sources := [], filter := none, aggregate := false, groupBy := [],
    columns := [.scalar (.column 0)], names := ["c"], orderBy := [], offset := 0, limit := some 1 }

/-- Window phase: for every source rows, each list of each result that the meaning of
{name}`firstOne` permits has at most one row. -/
theorem first_at_most_one (rows : List (List Value)) (result : Ranked (List Value))
    (permitted : firstOne.meaningOn context (Bag.ofList rows) result)
    (L : List (List Value)) (arranged : result.arrange L) : L.length ≤ 1 := by
  sql_select

#print axioms concatOrdered_not_listable
#print axioms concat_one_row
#print axioms concat_same_length
#print axioms concat_one_group
#print axioms concat_same_length_shadowed
#print axioms present_not_null
#print axioms first_sorted
#print axioms first_at_most_one

end SelectMeaningCases
