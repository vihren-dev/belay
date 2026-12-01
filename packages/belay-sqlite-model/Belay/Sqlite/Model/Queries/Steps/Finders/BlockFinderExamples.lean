import Belay.Sqlite.Model.Queries.Steps.Finders.BlockFinder
import Belay.Sqlite.Model.Queries.Steps.BlockCheckExamples

set_option doc.verso true

/-!
# Examples of the decoders and the finders of a block

The kernel evaluates the decoders of the text aggregates, and the bounded search of the finders of
a block with the Level 1 check:

- The decoder of {lit}`group_concat` reads the arrangement of a tie from {lit}`'b,a'`, and the
  certificate that it gives passes the check, over source rows and over a database.
- The decoders read the arrangement from a value of {lit}`string_agg` whose separator is inside a
  value, and from values of {lit}`json_group_array` and {lit}`json_group_object`.
- The search finds the row that {lit}`HAVING` reads, a choice that the result does not show.
- With a smaller limit, the same search stops at its limit and gives no certificate.
- The search finds the arrangement of a {lit}`group_concat` call that only {lit}`HAVING` reads,
  and the arrangement of a {lit}`jsonb_group_array` result column, which has no decoder.
-/

namespace Belay.Sqlite.Model.BlockFinderExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved
open Belay.Sqlite.Model.Certificates BlockCheckExamples

/-- An aggregate query without {lit}`FROM` sources, {lit}`WHERE`, {lit}`GROUP BY` and
{lit}`ORDER BY` over the given source rows. -/
def block (columns : List Output) (having : Option Expr := none) : Query :=
  { sources := [], filter := none, aggregate := true, groupBy := [], columns,
    names := columns.map fun _ => "c", orderBy := [], offset := 0, limit := none, having }

/-- {lit}`SELECT group_concat(c0)` over the source rows. -/
def concatRows : Query := block [.aggregate (.groupConcat (.column 0) none)]

-- The decoder reads the reverse arrangement from `'b,a'`.
example : (Aggregate.groupConcat (.column 0) none).decodeArrangement context lettersAB
    (text "b,a") = some [[text "b"], [text "a"]] := by decide +kernel

-- The first proposal of the decoder is the certificate `bFirst`, and it passes the check.
example : (concatRows.finderOn context).search Prod.fst sameCanon lettersAB reversed 1 =
    .found bFirst := by decide +kernel

/-- So the meaning permits {name}`reversed` over the rows. -/
theorem reversed_permitted_on : ∃ permitted,
    concatRows.meaningOn context (Bag.ofList lettersAB) permitted ∧
      permitted.canon = reversed.canon :=
  Query.searchWithOn_found (limit := 1) (c := bFirst)
    (candidates := ((concatRows.finderOn context).proposals lettersAB reversed).toList) rfl
    (by decide +kernel)

-- The finder over the database reads the source rows of the table, with the same result.
example : (concat.finder context none).search Prod.fst sameCanon letters reversed 1 =
    .found bFirst := by decide +kernel

/-- {lit}`string_agg(c0, '-')`: the separator {lit}`-` is also inside the value {lit}`'a-'`. -/
def dashed : Aggregate := .groupConcat (.column 0) (some (.literal (text "-")))

-- The rows `'a-'`, `'b'` give `'a--b'`, and in reverse order `'b-a-'`.
example : dashed.decodeArrangement context [[text "a-"], [text "b"]] (text "b-a-") =
    some [[text "b"], [text "a-"]] := by decide +kernel

-- `json_group_array(c0)` over `'a'`, `'b'` in reverse order gives `["b","a"]`.
example : (Aggregate.jsonGroupArray (.column 0) false).decodeArrangement context lettersAB
    (text "[\"b\",\"a\"]") = some [[text "b"], [text "a"]] := by decide +kernel

/-- Three rows of a label and a value; the label of the second row is NULL. -/
def labelled : List (List Value) :=
  [[text "k", .integer 1], [.null, .integer 2], [text "m", .integer 3]]

-- A row with a NULL label adds no member, so the decoder puts it last.
example : (Aggregate.jsonGroupObject (.column 0) (.column 1) false).decodeArrangement context
    labelled (text "{\"m\":3,\"k\":1}") =
      some [[text "m", .integer 3], [text "k", .integer 1], [.null, .integer 2]] := by
  decide +kernel

/-- {lit}`SELECT count(*) HAVING c0 = 'b'` over the source rows. The default row of
{lit}`HAVING` is the first row of the group, {lit}`'a'`, so the sample has no row. -/
def countIfB : Query :=
  block [.aggregate .countRows] (some (.compare .eq none (.column 0) (.literal (text "b"))))

/-- The ranked result with the one row {lit}`2`. -/
def two : Ranked (List Value) := [Bag.ofList [[.integer 2]]]

/-- The certificate whose {lit}`HAVING` reads the row {lit}`'b'`. -/
def havingB : BlockCertificate := { groups := [(lettersAB, { havingRow := some [text "b"] })] }

-- The search tries the default, then the row `'a'`, then the row `'b'`, which passes.
example : (countIfB.finderOn context).search Prod.fst sameCanon lettersAB two 3 =
    .found havingB := by decide +kernel

/-- So the meaning over the rows permits a ranked result whose canonical form is the canonical
form of {name}`two`. -/
theorem two_permitted : ∃ permitted,
    countIfB.meaningOn context (Bag.ofList lettersAB) permitted ∧ permitted.canon = two.canon :=
  Query.searchWithOn_found (limit := 3) (c := havingB)
    (candidates := ((countIfB.finderOn context).proposals lettersAB two).toList) rfl
    (by decide +kernel)

-- With the limit 2, the search stops before the row `'b'` and gives no certificate.
example : (countIfB.finderOn context).search Prod.fst sameCanon lettersAB two 2 =
    .stoppedAtLimit := by decide +kernel

/-- {lit}`SELECT count(*) HAVING group_concat(c0) = 'b,a'` over the source rows. In the order of
the group the call gives {lit}`'a,b'`, so the default certificate gives no row. -/
def countIfReversed : Query :=
  { block [.aggregate .countRows]
      (some (.compare .eq none (.aggregateValue 0) (.literal (text "b,a")))) with
    aggregates := [.groupConcat (.column 0) none] }

/-- The certificate whose call {lit}`group_concat(c0)` reads the rows in reverse order. -/
def callReversed : BlockCertificate :=
  { groups := [(lettersAB,
      { calls := [(.groupConcat (.column 0) none, { rows := some [[text "b"], [text "a"]] })] })] }

-- The search tries the default, then the reverse arrangement of the call, which passes.
example : (countIfReversed.finderOn context).search Prod.fst sameCanon lettersAB two 2 =
    .found callReversed := by decide +kernel

-- With the limit 1, the search stops after the default and gives no certificate.
example : (countIfReversed.finderOn context).search Prod.fst sameCanon lettersAB two 1 =
    .stoppedAtLimit := by decide +kernel

/-- {lit}`SELECT jsonb_group_array(c0)` over the source rows. The decoders read no JSONB. -/
def binaryArray : Query := block [.aggregate (.jsonGroupArray (.column 0) true)]

/-- The certificate whose result column reads the rows in reverse order. -/
def columnReversed : BlockCertificate :=
  { groups := [(lettersAB, { columns := [(0, { rows := some [[text "b"], [text "a"]] })] })] }

/-- The ranked result of {name}`binaryArray` with {name}`columnReversed`: the JSONB array of
{lit}`'b'` and {lit}`'a'`. -/
def binaryReversed : Ranked (List Value) := binaryArray.rankedRun context lettersAB columnReversed

-- The decoder proposes nothing, and the search tries the default, then the reverse arrangement
-- of the result column, which passes.
example : (binaryArray.finderOn context).search Prod.fst sameCanon lettersAB binaryReversed 2 =
    .found columnReversed := by decide +kernel

end Belay.Sqlite.Model.BlockFinderExamples
