import Belay.Sqlite.Model.Queries.Steps.RecordChoices

set_option doc.verso true

/-!
# Choices of group readers

The kernel checks independent readers of a group and the bag of records from those groups.

- A bare column over {lit}`'a'` and {lit}`'A'` in one group under {lit}`NOCASE` reads either row.
- {lit}`HAVING` reads a bare column, so the group is kept with one row and removed with the other.
- {lit}`json_group_array` over a JSON value {lit}`{}` and a text {lit}`'{}'` permits both orders,
  which give different texts.
- A bare column next to {lit}`min` reads the deciding row of {lit}`min` in the sample, and any
  other row of the group with a certificate: each reader chooses its row independently.

In each case the certainty test of the group is false. The certainty test of the records is
false over the uncertain group, and true over a certain group and for a query that is not an
aggregate query.
-/

namespace Belay.Sqlite.Model.GroupStepExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved

/-- A valid group choice whose evaluated outcome equals the requested record permits it.
Proof sketch: use the soundness of the reader choices and the computed equality. -/
private theorem permits (context : EvalContext) (query : Query) (rows : GroupRows)
    (c : GroupCertificate)
    (out : Option Record) (valid : c.valid context query rows = true)
    (equal : query.groupOutcome context rows c = out) :
    query.groupMeaning context (Bag.ofList rows) out :=
  equal ▸ Query.groupMeaning_of_valid ((GroupCertificate.valid_iff ..).mp valid)

/-- The TEXT value of a string. -/
def text (string : String) : Value := .text string.toUTF8.toList

/-- The context of the examples: no parameter and no subquery. -/
def context : EvalContext := .plain 0

/-- An aggregate query without {lit}`FROM` sources, {lit}`WHERE` and {lit}`ORDER BY` with the
given result columns and {lit}`GROUP BY` terms. -/
def block (columns : List Output) (groupBy : List (Expr × Collation)) : Query :=
  { sources := [], filter := none, aggregate := true, groupBy, columns,
    names := columns.map fun _ => "c", orderBy := [], offset := 0, limit := none }

/-- The rows {lit}`'a'` and {lit}`'A'`: one group under {lit}`NOCASE`. -/
def lettersCase : List (List Value) := [[text "a"], [text "A"]]

/-- {lit}`SELECT c0, count(*) GROUP BY c0 COLLATE NOCASE`. -/
def nocaseGroup : Query := block [.scalar (.column 0), .aggregate .countRows] [(.column 0, .nocase)]

/-- The sample of the group reads {lit}`'a'`, the first row. -/
example : nocaseGroup.groupOutcome context lettersCase {} =
    some ([text "a", .integer 2], []) := by decide +kernel

/-- The meaning of the group also permits {lit}`'A'`, with the second row as the row of the bare
column. -/
example : nocaseGroup.groupMeaning context (Bag.ofList lettersCase)
    (some ([text "A", .integer 2], [])) :=
  permits context nocaseGroup lettersCase { columnRows := [(0, [text "A"])] } _
    (by decide +kernel) (by decide +kernel)

/-- The certainty test of the group is false. -/
example : groupRecordCertain context nocaseGroup lettersCase = false := by decide +kernel

/-- The block certificate that makes the bare column read {lit}`'A'`. -/
def readsUpper : BlockCertificate :=
  { groups := [(lettersCase, { columnRows := [(0, [text "A"])] })] }

/-- The record relation permits the bag of the record with {lit}`'A'`: the certificate
{name}`readsUpper` is valid ({name}`Query.recordsMeaning_of_valid`). -/
example : nocaseGroup.recordsMeaning context (Bag.ofList lettersCase)
    (Bag.ofList [([text "A", .integer 2], [])]) := by
  have valid := (BlockCertificate.valid_iff ..).mp (show
      readsUpper.valid context nocaseGroup lettersCase = true by decide +kernel)
  have permitted := Query.recordsMeaning_of_valid (context := context) (query := nocaseGroup)
    lettersCase (c := readsUpper) fun e m => (GroupCertificate.valid_iff ..).mpr (valid.1 e m).2.2.2
  have shown : records context nocaseGroup lettersCase readsUpper =
      [([text "A", .integer 2], [])] := by decide +kernel
  rwa [shown] at permitted

/-- Two rows with an id and a name, in one group. -/
def named : List (List Value) := [[.integer 1, text "x"], [.integer 2, text "y"]]

/-- {lit}`SELECT count(*) HAVING c1 = 'y'`: {lit}`HAVING` reads a bare column. -/
def havingY : Query :=
  { block [.aggregate .countRows] [] with
    having := some (.compare .eq none (.column 1) (.literal (text "y"))) }

/-- The sample reads the first row, so {lit}`HAVING` removes the group. -/
example : havingY.groupOutcome context named {} = none := by decide +kernel

/-- The meaning also permits the record of the group, with the second row as the row of
{lit}`HAVING`. -/
example : havingY.groupMeaning context (Bag.ofList named)
    (some ([.integer 2], [])) :=
  permits context havingY named { havingRow := some [.integer 2, text "y"] } _
    (by decide +kernel) (by decide +kernel)

/-- The certainty test of the group is false. -/
example : groupRecordCertain context havingY named = false := by decide +kernel

/-- Two rows whose member {lit}`a` is the object {lit}`{}` and the text {lit}`'{}'`. -/
def objectAndText : List (List Value) := [[text "{\"a\":{}}"], [text "{\"a\":\"{}\"}"]]

/-- {lit}`SELECT json_group_array(json_extract(c0, '$.a'))`: the first row gives {lit}`{}` with
the JSON subtype and the second the text {lit}`{}` without it. -/
def jsonArray : Query :=
  block [.aggregate (.jsonGroupArray
    (.json .extract (.cons (.column 0) (.cons (.literal (text "$.a")) .nil))))] []

/-- The sample is {lit}`[{},"{}"]`. -/
example : jsonArray.groupOutcome context objectAndText {} =
    some ([text "[{},\"{}\"]"], []) := by decide +kernel

/-- The meaning also permits {lit}`["{}",{}]`, with the rows of the call in the other order. -/
example : jsonArray.groupMeaning context (Bag.ofList objectAndText)
    (some ([text "[\"{}\",{}]"], [])) :=
  permits context jsonArray objectAndText
    { columns := [(0, { rows := some objectAndText.reverse })] } _
    (by decide +kernel) (by decide +kernel)

/-- The certainty test of the group is false. -/
example : groupRecordCertain context jsonArray objectAndText = false := by decide +kernel

/-- Two rows with a value and a name, in one group: the least value is in the second row. -/
def valued : List (List Value) := [[.integer 2, text "x"], [.integer 1, text "y"]]

/-- {lit}`SELECT c1, min(c0)`: a bare column next to {lit}`min`, which is the deciding call. -/
def bareMin : Query :=
  { block [.scalar (.column 1), .aggregate (.min (.column 0) .binary)] [] with
    deciding := some (.min (.column 0) .binary) }

/-- The sample reads the deciding row of {lit}`min`, the row of the least value. -/
example : bareMin.groupOutcome context valued {} =
    some ([text "y", .integer 1], []) := by decide +kernel

/-- The meaning also permits the name of the other row next to the least value: the bare column
chooses its row independently of {lit}`min`. -/
example : bareMin.groupMeaning context (Bag.ofList valued)
    (some ([text "x", .integer 1], [])) :=
  permits context bareMin valued { columnRows := [(0, [.integer 2, text "x"])] } _
    (by decide +kernel) (by decide +kernel)

/-- The certainty test of the group is false. -/
example : groupRecordCertain context bareMin valued = false := by decide +kernel

/-- {lit}`SELECT count(*) GROUP BY c0 COLLATE NOCASE`: no reader of the group reads a row. -/
def countGroup : Query := block [.aggregate .countRows] [(.column 0, .nocase)]

/-- {lit}`SELECT c0` with no aggregate: the record of each row. -/
def plainRows : Query := { block [.scalar (.column 0)] [] with aggregate := false }

/-- On the rows {name}`lettersCase`, the certainty test of the records is false for
{name}`nocaseGroup`, true for {name}`countGroup` and true for {name}`plainRows`. -/
example : recordsCertain context nocaseGroup lettersCase = false ∧
    recordsCertain context countGroup lettersCase = true ∧
    recordsCertain context plainRows lettersCase = true := by decide +kernel

/-- Each row has a different spelling of the same NOCASE grouping key. Its second
column identifies the row and its third column is true only on the last row. -/
private def spellings : GroupRows :=
  [[text "aa", .integer 0, .integer 0], [text "aA", .integer 1, .integer 0],
   [text "Aa", .integer 2, .integer 0], [text "AA", .integer 3, .integer 1]]

/-- Read the projected key, bare column, HAVING condition and hidden sort key independently. -/
private def independent : Query :=
  { block [.scalar (.column 0), .scalar (.column 1)] [(.column 0, .nocase)] with
    having := some (.column 2), orderBy := [{ key := .expression (.column 1) }] }

/-- The projected key reads row 1, the bare column reads row 2, HAVING reads row 3 and
the sort expression reads row 0. No individual row gives this record. -/
example : independent.groupMeaning context (Bag.ofList spellings)
    (some ([text "aA", .integer 2], [.integer 0])) :=
  permits context independent spellings
    { columnRows := [(0, spellings[1]!), (1, spellings[2]!)],
      havingRow := some spellings[3]!, orderRows := [(0, spellings[0]!)] } _
    (by decide +kernel) (by decide +kernel)

end Belay.Sqlite.Model.GroupStepExamples
