import Belay.Sqlite.Model.Queries.Steps.BlockMeaning
import Belay.Sqlite.Model.Queries.Steps.Finders.BlockFinderExamples

set_option doc.verso true

/-!
# Examples of choices at the level of the block meaning

The kernel checks, at the level of the meaning of a block ({lit}`Query.meaningOn`), that the
meaning permits two different results for each of the first three blocks without {lit}`FROM`
sources. Each result is the run of the evaluator with a valid certificate
({lit}`Query.meaningOn_rankedRun`). For the fourth block it checks the certificate that the search
finds:

- {lit}`SELECT c0, count(*) GROUP BY c0 COLLATE NOCASE` over {lit}`'a'` and {lit}`'A'`: the group
  key as a result column reads either row of the one group;
- {lit}`SELECT json_array(json_extract(c0, '$.a')), count(*) GROUP BY json_extract(c0, '$.a')`
  over a member {lit}`a` that is the object {lit}`{}` in one row and the text {lit}`'{}'` in the
  other: the two values are one group, but the result column gives {lit}`[{}]` or
  {lit}`["{}"]`, as native SQLite does;
- {lit}`SELECT min(c0 COLLATE NOCASE)` over {lit}`'a'` and {lit}`'A'`: the two values tie, and
  {lit}`min` gives either one;
- {lit}`SELECT count(*) HAVING group_concat(c0) = 'b,a'` over {lit}`'a'` and {lit}`'b'`: the
  search finds the certificate that arranges the call that only {lit}`HAVING` reads, and the
  meaning permits its result.
-/

namespace Belay.Sqlite.Model.ChoiceMeaningExamples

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
def nocaseKey : Query := block [.scalar (.column 0), .aggregate .countRows] [(.column 0, .nocase)]

/-- The certificate whose group key reads the row {lit}`'A'`. -/
def keyUpper : BlockCertificate :=
  { groups := [(lettersCase, { columnRows := [(0, [text "A"])] })] }

/-- The meaning permits the key {lit}`'a'` of the default certificate and the key {lit}`'A'` of
{name}`keyUpper`, each with the count 2. -/
example : nocaseKey.meaningOn context (Bag.ofList lettersCase)
      (nocaseKey.rankedRun context lettersCase {}) ∧
    nocaseKey.meaningOn context (Bag.ofList lettersCase)
      (nocaseKey.rankedRun context lettersCase keyUpper) ∧
    nocaseKey.rankedRun context lettersCase {} = [Bag.ofList [[text "a", .integer 2]]] ∧
    nocaseKey.rankedRun context lettersCase keyUpper =
      [Bag.ofList [[text "A", .integer 2]]] :=
  ⟨Query.meaningOn_rankedRun rfl rfl (BlockCertificate.valid_default ..),
    Query.meaningOn_rankedRun rfl rfl (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- Two rows whose member {lit}`a` is the object {lit}`{}` and the text {lit}`'{}'`. -/
def objectAndText : List (List Value) := [[text "{\"a\":{}}"], [text "{\"a\":\"{}\"}"]]

/-- {lit}`json_extract(c0, '$.a')`: the object {lit}`{}` with the JSON subtype in the first row,
and the text {lit}`'{}'` without it in the second. -/
def member : Expr := .json .extract (.cons (.column 0) (.cons (.literal (text "$.a")) .nil))

/-- {lit}`SELECT json_array(json_extract(c0, '$.a')), count(*) GROUP BY json_extract(c0, '$.a')`. -/
def jsonKey : Query :=
  block [.scalar (.json .array (.cons member .nil)), .aggregate .countRows] [(member, .binary)]

/-- The certificate whose result column reads the second row. -/
def keyText : BlockCertificate :=
  { groups := [(objectAndText, { columnRows := [(0, [text "{\"a\":\"{}\"}"])] })] }

/-- The two rows are one group of count 2, and the meaning permits {lit}`[{}]` and
{lit}`["{}"]`. -/
example : jsonKey.meaningOn context (Bag.ofList objectAndText)
      (jsonKey.rankedRun context objectAndText {}) ∧
    jsonKey.meaningOn context (Bag.ofList objectAndText)
      (jsonKey.rankedRun context objectAndText keyText) ∧
    jsonKey.rankedRun context objectAndText {} = [Bag.ofList [[text "[{}]", .integer 2]]] ∧
    jsonKey.rankedRun context objectAndText keyText =
      [Bag.ofList [[text "[\"{}\"]", .integer 2]]] :=
  ⟨Query.meaningOn_rankedRun rfl rfl (BlockCertificate.valid_default ..),
    Query.meaningOn_rankedRun rfl rfl (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- {lit}`SELECT min(c0 COLLATE NOCASE)`. -/
def leastNocase : Query := block [.aggregate (.min (.column 0) .nocase)] []

/-- The certificate whose {lit}`min` reads {lit}`'A'` first. -/
def minUpper : BlockCertificate :=
  { groups := [(lettersCase, { columns := [(0, { rows := some lettersCase.reverse })] })] }

/-- The meaning permits {lit}`'a'` and {lit}`'A'`. -/
example : leastNocase.meaningOn context (Bag.ofList lettersCase)
      (leastNocase.rankedRun context lettersCase {}) ∧
    leastNocase.meaningOn context (Bag.ofList lettersCase)
      (leastNocase.rankedRun context lettersCase minUpper) ∧
    leastNocase.rankedRun context lettersCase {} = [Bag.ofList [[text "a"]]] ∧
    leastNocase.rankedRun context lettersCase minUpper = [Bag.ofList [[text "A"]]] :=
  ⟨Query.meaningOn_rankedRun rfl rfl (BlockCertificate.valid_default ..),
    Query.meaningOn_rankedRun rfl rfl (by decide +kernel), by decide +kernel, by decide +kernel⟩

open BlockFinderExamples BlockCheckExamples in
/-- Two statements about {name}`countIfReversed` over the rows {lit}`'a'` and {lit}`'b'`:
* the meaning permits a result whose canonical form is that of {name}`two`, the result of one row
  with count 2: the search finds the certificate {name}`callReversed`, which arranges the call that
  only {lit}`HAVING` reads as {lit}`'b'`, {lit}`'a'` ({name}`Query.searchWithOn_found`);
* the run of the evaluator with {name}`callReversed` is a result that the meaning permits
  ({name}`Query.meaningOn_rankedRun`). -/
theorem having_call_permitted : (∃ permitted,
      countIfReversed.meaningOn context (Bag.ofList lettersAB) permitted ∧
        permitted.canon = two.canon) ∧
    countIfReversed.meaningOn context (Bag.ofList lettersAB)
      (countIfReversed.rankedRun context lettersAB callReversed) :=
  ⟨Query.searchWithOn_found (limit := 2) (c := callReversed)
    (candidates := ((countIfReversed.finderOn context).proposals lettersAB two).toList) rfl
    (by decide +kernel),
    Query.meaningOn_rankedRun rfl rfl (by decide +kernel)⟩

end Belay.Sqlite.Model.ChoiceMeaningExamples
