import Belay.Sqlite.Model.Queries.Steps.Finders.BlockFinderExamples

set_option doc.verso true

/-!
# Examples of the lazy proposals of the finders of a block

Compiled searches find a certificate on the first proposal. Their inputs include tie groups
large enough to make enumeration expensive.

- {lit}`SELECT DISTINCT c1 LIMIT 1`: each class has one member. The default arrangement
  has twelve tie arrangements, one for each record that {lit}`LIMIT` can take, and the search
  builds only the first.
- {lit}`SELECT group_concat(c1)` with the rows in reverse order: the decoder reads the
  arrangement, and the changes of the readers arrange the rows of the call.
- {lit}`SELECT c1 ORDER BY c0 LIMIT 20` over forty rows of one tie group: the window cuts the
  group, and the candidates could choose the twenty rows that it takes in 137,846,528,820 ways.
  The first candidate is the default order, and the search makes no other choice.

The kernel checks the number of DISTINCT choices for twelve records, a nondefault spelling
and a nondefault sort key. For concat and the JSON array and object aggregates, each decoder
finds the reverse order of seven rows in one check. The candidates alone stop at that limit.
The kernel also checks the order of lazy permutations. A compiled search reads only the first
permutation of 2000 numbers.
-/

namespace Belay.Sqlite.Model.LazyFinderExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved
open Belay.Sqlite.Model.Certificates BlockCheckExamples BlockFinderExamples

/-- The twelve letters {lit}`'a'` to {lit}`'l'`. -/
def twelveLetters : List String := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l"]

/-- The source rows: the key {lit}`0` with each of the twelve letters. -/
def twelveRows : List (List Value) := twelveLetters.map fun letter => [.integer 0, text letter]

/-- {lit}`SELECT DISTINCT c1 LIMIT 1` over the source rows, without {lit}`ORDER BY`: all records
are one tie group. -/
def firstDistinct : Query :=
  { sources := [], filter := none, aggregate := false, groupBy := [],
    columns := [.scalar (.column 1)], names := ["c"], orderBy := [], offset := 0,
    limit := some 1, distinct := some [.binary] }

#guard firstDistinct.findOn context twelveRows
    [Bag.ofList [[text "a"]]] 1 == .found {}

/-- {lit}`SELECT group_concat(c1)` over the source rows. -/
def concatLetters : Query := block [.aggregate (.groupConcat (.column 1) none)]

/-- The certificate whose result column reads the rows in reverse order. -/
def lettersReversed : BlockCertificate :=
  { groups := [(twelveRows, { columns := [(0, { rows := some twelveRows.reverse })] })] }

#guard concatLetters.findOn context twelveRows
    [Bag.ofList [[text (String.intercalate "," twelveLetters.reverse)]]] 1 == .found lettersReversed

/-- Test the block finder on seven distinct source rows. Its first checked proposal must use
the reverse order of the rows. The candidates without the decoder must miss the same target
with the same budget of one check. -/
private def decodesReverse (call : Aggregate) (target : String) : Bool :=
  let rows := twelveRows.take 7
  let query := block [.aggregate call]
  let result := [Bag.ofList [[text target]]]
  let certificate : BlockCertificate :=
    { groups := [(rows, { columns := [(0, { rows := some rows.reverse })] })] }
  let candidates := query.blockCandidates context rows (fun _ => []) none
  query.findOn context rows result 1 == .found certificate &&
    candidates.search (fun c => query.checkOn context rows c result) 1 ==
      .stoppedAtLimit

/-- The concat decoder reads each operand separated by a single dash. Both SQL names
{lit}`string_agg` and {lit}`group_concat` resolve to this call. -/
example : decodesReverse (.groupConcat (.column 1) (some (.literal (text "-"))))
    "g-f-e-d-c-b-a" = true := by decide +kernel

/-- The JSON array decoder reads the order of its seven string elements. -/
example : decodesReverse (.jsonGroupArray (.column 1) false)
    "[\"g\",\"f\",\"e\",\"d\",\"c\",\"b\",\"a\"]" = true := by decide +kernel

/-- The JSON object decoder reads the order of the keys even when each value is zero. -/
example : decodesReverse (.jsonGroupObject (.column 1) (.column 0) false)
    "{\"g\":0,\"f\":0,\"e\":0,\"d\":0,\"c\":0,\"b\":0,\"a\":0}" = true := by decide +kernel

/-- Forty source rows with the key {lit}`0` and the numbers {lit}`0` to {lit}`39`. -/
def fortyRows : List (List Value) :=
  (List.range 40).map fun number => [.integer 0, .integer (Int.ofNat number)]

/-- The order {lit}`ORDER BY c0`. -/
def byKey : List SortTerm := [{ key := .expression (.column 0) }]

/-- {lit}`SELECT c1 ORDER BY c0 LIMIT 20`: the window cuts the one tie group. -/
def firstTwenty : Query :=
  { firstDistinct with orderBy := byKey, limit := some 20, distinct := none }

#guard firstTwenty.findOn context fortyRows
    (firstTwenty.rankedRun context fortyRows {}) 1 == .found {}

/-- Twelve identical outputs except for the final spelling, equal under NOCASE. -/
private def spellings : List (List Value) :=
  List.replicate 11 [.integer 0, text "a"] ++ [[.integer 0, text "A"]]

/-- The finder checks the last spelling on its first proposal. Its certificate moves one
copy of that spelling to the front and keeps all eleven copies of the other spelling. -/
example :
    let query := { firstDistinct with distinct := some [.nocase] }
    let input := records context query spellings
    query.findOn context spellings [Bag.ofList [[text "A"]]] 1 =
      .found { distinct := some input.reverse } := by decide +kernel

/-- Without a target row, these twelve records have exactly two representative choices. -/
example : (representativeOrders (sameRecord [.nocase]) (fun _ => false)
    (records context firstDistinct spellings)).toList.length = 2 := by decide +kernel

/-- Two classes with the same spelling within each class. The last record moves class A
before class B when the finder chooses its sort key. -/
private def sortChoices : List (List Value) :=
  List.replicate 10 [.integer 3, text "A"] ++ [[.integer 2, text "B"], [.integer 1, text "A"]]

/-- The second proposal keeps the last A. Its key puts A first under a limit of one. -/
example :
    let query := { firstDistinct with orderBy := byKey }
    let input := records context query sortChoices
    query.findOn context sortChoices [Bag.ofList [[text "A"]]] 2 =
      .found { distinct := some input.reverse } := by decide +kernel

-- The lazy permutations have the order of `permutationsOf`.
example : (Proposals.permutations [1, 2, 3]).toList = permutationsOf [1, 2, 3] := by decide +kernel

-- The first permutation of 2000 numbers takes a number of steps that grows with the length of the
-- list. An insertion that made each position of a list at once would take about a billion steps.
#guard (Proposals.permutations (List.range 2000)).search (fun _ => true) 1 ==
  .found (List.range 2000)

end Belay.Sqlite.Model.LazyFinderExamples
