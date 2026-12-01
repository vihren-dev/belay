import Belay.Sqlite.Model.Queries.Steps.RecordsStepValid

set_option doc.verso true

/-!
# Examples of the step of a group

The kernel checks four cases of the step of one group ({lit}`groupRecordStep`) and one case of
the step of the records ({lit}`recordsStep`).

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
example : (groupRecordStep context nocaseGroup).sample lettersCase =
    some ([text "a", .integer 2], []) := by decide +kernel

/-- The meaning of the group also permits {lit}`'A'`, with the second row as the row of the bare
column. -/
example : (groupRecordStep context nocaseGroup).meaning (Bag.ofList lettersCase)
    (some ([text "A", .integer 2], [])) :=
  ((groupRecordStep_lawful context nocaseGroup).meaning_iff lettersCase _).mpr
    ⟨{ columnRows := [(0, [text "A"])] }, by decide +kernel, by decide +kernel⟩

/-- The certainty test of the group is false. -/
example : (groupRecordTest context nocaseGroup).test lettersCase = false := by decide +kernel

/-- The block certificate that makes the bare column read {lit}`'A'`. -/
def readsUpper : BlockCertificate :=
  { groups := [(lettersCase, { columnRows := [(0, [text "A"])] })] }

/-- The step of the records permits the bag of the record with {lit}`'A'`: the certificate
{name}`readsUpper` is valid ({name}`recordsStep_permits`). -/
example : (recordsStep context nocaseGroup).meaning (Bag.ofList lettersCase)
    (Bag.ofList [([text "A", .integer 2], [])]) := by
  have permitted := recordsStep_permits (context := context) (query := nocaseGroup)
    (rows := lettersCase) (certificate := readsUpper) (by decide +kernel)
  have kept : filtered context nocaseGroup lettersCase = lettersCase := by decide +kernel
  rw [kept] at permitted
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
example : (groupRecordStep context havingY).sample named = none := by decide +kernel

/-- The meaning also permits the record of the group, with the second row as the row of
{lit}`HAVING`. -/
example : (groupRecordStep context havingY).meaning (Bag.ofList named)
    (some ([.integer 2], [])) :=
  ((groupRecordStep_lawful context havingY).meaning_iff named _).mpr
    ⟨{ havingRow := some [.integer 2, text "y"] }, by decide +kernel, by decide +kernel⟩

/-- The certainty test of the group is false. -/
example : (groupRecordTest context havingY).test named = false := by decide +kernel

/-- Two rows whose member {lit}`a` is the object {lit}`{}` and the text {lit}`'{}'`. -/
def objectAndText : List (List Value) := [[text "{\"a\":{}}"], [text "{\"a\":\"{}\"}"]]

/-- {lit}`SELECT json_group_array(json_extract(c0, '$.a'))`: the first row gives {lit}`{}` with
the JSON subtype and the second the text {lit}`{}` without it. -/
def jsonArray : Query :=
  block [.aggregate (.jsonGroupArray
    (.json .extract (.cons (.column 0) (.cons (.literal (text "$.a")) .nil))))] []

/-- The sample is {lit}`[{},"{}"]`. -/
example : (groupRecordStep context jsonArray).sample objectAndText =
    some ([text "[{},\"{}\"]"], []) := by decide +kernel

/-- The meaning also permits {lit}`["{}",{}]`, with the rows of the call in the other order. -/
example : (groupRecordStep context jsonArray).meaning (Bag.ofList objectAndText)
    (some ([text "[\"{}\",{}]"], [])) :=
  ((groupRecordStep_lawful context jsonArray).meaning_iff objectAndText _).mpr
    ⟨{ columns := [(0, { rows := some objectAndText.reverse })] }, by decide +kernel,
      by decide +kernel⟩

/-- The certainty test of the group is false. -/
example : (groupRecordTest context jsonArray).test objectAndText = false := by decide +kernel

/-- Two rows with a value and a name, in one group: the least value is in the second row. -/
def valued : List (List Value) := [[.integer 2, text "x"], [.integer 1, text "y"]]

/-- {lit}`SELECT c1, min(c0)`: a bare column next to {lit}`min`, which is the deciding call. -/
def bareMin : Query :=
  { block [.scalar (.column 1), .aggregate (.min (.column 0) .binary)] [] with
    deciding := some (.min (.column 0) .binary) }

/-- The sample reads the deciding row of {lit}`min`, the row of the least value. -/
example : (groupRecordStep context bareMin).sample valued =
    some ([text "y", .integer 1], []) := by decide +kernel

/-- The meaning also permits the name of the other row next to the least value: the bare column
chooses its row independently of {lit}`min`. -/
example : (groupRecordStep context bareMin).meaning (Bag.ofList valued)
    (some ([text "x", .integer 1], [])) :=
  ((groupRecordStep_lawful context bareMin).meaning_iff valued _).mpr
    ⟨{ columnRows := [(0, [.integer 2, text "x"])] }, by decide +kernel, by decide +kernel⟩

/-- The certainty test of the group is false. -/
example : (groupRecordTest context bareMin).test valued = false := by decide +kernel

/-- {lit}`SELECT count(*) GROUP BY c0 COLLATE NOCASE`: no reader of the group reads a row. -/
def countGroup : Query := block [.aggregate .countRows] [(.column 0, .nocase)]

/-- {lit}`SELECT c0` with no aggregate: the record of each row. -/
def plainRows : Query := { block [.scalar (.column 0)] [] with aggregate := false }

/-- On the rows {name}`lettersCase`, the certainty test of the records is false for
{name}`nocaseGroup`, true for {name}`countGroup` and true for {name}`plainRows`. -/
example : (recordsTest context nocaseGroup).test lettersCase = false ∧
    (recordsTest context countGroup).test lettersCase = true ∧
    (recordsTest context plainRows).test lettersCase = true := by decide +kernel

end Belay.Sqlite.Model.GroupStepExamples
