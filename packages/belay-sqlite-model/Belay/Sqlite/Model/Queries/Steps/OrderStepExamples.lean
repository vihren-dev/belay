import Belay.Sqlite.Model.Queries.Steps.OrderStepAgreement

set_option doc.verso true

/-! Checked examples of the tail of a query block
({name (full := Belay.Sqlite.Model.Resolved.Query.orderTail)}`Query.orderTail`): DISTINCT under
NOCASE over {lit}`'a'` and {lit}`'A'` permits each row; LIMIT 1 and OFFSET 1 over a tie permit
each member of the tie; ORDER BY with a full tie and no LIMIT gives one ranking. Each permitted
result comes from a valid choice by the law of the tail
({name (full := Belay.Sqlite.Model.Resolved.Query.orderTail_lawful)}`Query.orderTail_lawful`),
and the certainty test
({name (full := Belay.Sqlite.Model.Resolved.Query.orderTailCertainty)}`Query.orderTailCertainty`)
is false where more than one result is permitted and true on the full tie. -/

namespace Belay.Sqlite.Model.Resolved.OrderStepExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The TEXT value of a string. -/
def text (string : String) : Value := .text string.toUTF8.toList

/-- The context of the examples: no parameter and no subquery. -/
def context : EvalContext := .plain 0

/-- {lit}`SELECT c1` with no {lit}`FROM` sources and no {lit}`WHERE`, with the given DISTINCT,
ORDER BY terms, OFFSET and LIMIT. -/
def block (distinct : Option (List Collation)) (orderBy : List SortTerm) (offset : Nat)
    (limit : Option Nat) : Query :=
  { sources := [], filter := none, aggregate := false, groupBy := [],
    columns := [.scalar (.column 1)], names := ["c"], orderBy, offset, limit, distinct }

/-- The records of a query over source rows with the default certificate: the input of the
tail. -/
def found (query : Query) (rows : List (List Value)) : List Record :=
  records context query (filtered context query rows) {}

/-- For each query, source rows and tail choice that is valid on the records, with the run
{lit}`run`: the tail permits the ranking that {lit}`run` shows ({name}`Step.Lawful.sound`). -/
theorem permits (query : Query) (rows : List (List Value))
    (choice : Option (List Record) × List (List Record)) (run : List (List (List Value)))
    (valid : query.orderTail.valid (found query rows) choice = true)
    (runs : query.orderTail.stepWith (found query rows) choice = run) :
    query.orderTail.meaning (query.orderTail.form (found query rows)) (run.map Bag.ofList) := by
  have h := query.orderTail_lawful.sound valid
  rwa [runs] at h

/-- The rows {lit}`'a'` and {lit}`'A'` in the column 1, equal under NOCASE. -/
def lettersCase : List (List Value) := [[.integer 1, text "a"], [.integer 1, text "A"]]

/-- {lit}`SELECT DISTINCT c1 COLLATE NOCASE`. -/
def distinctNocase : Query := block (some [.nocase]) [] 0 none

-- The default choice keeps 'a'; the arrangement 'A', 'a' keeps 'A'. Both are permitted.
example : distinctNocase.results context lettersCase = [[text "a"]] := by decide +kernel
example : distinctNocase.orderTail.meaning (distinctNocase.orderTail.form
    (found distinctNocase lettersCase)) [Bag.ofList [[text "a"]]] :=
  permits _ _ (none, []) [[[text "a"]]] (by decide +kernel) (by decide +kernel)
example : distinctNocase.orderTail.meaning (distinctNocase.orderTail.form
    (found distinctNocase lettersCase)) [Bag.ofList [[text "A"]]] :=
  permits _ _ (some [([text "A"], []), ([text "a"], [])], []) [[[text "A"]]] (by decide +kernel)
    (by decide +kernel)
example : distinctNocase.results context lettersCase
    { distinct := some [([text "A"], []), ([text "a"], [])] } = [[text "A"]] := by decide +kernel
example : BlockCertificate.Valid context distinctNocase lettersCase
    { distinct := some [([text "A"], []), ([text "a"], [])] } := by decide +kernel
example : distinctNocase.orderTailCertainty.test (found distinctNocase lettersCase) = false := by
  decide +kernel

/-- Two rows that tie on the column 0, and a third row after them. -/
def tied : List (List Value) :=
  [[.integer 1, text "x"], [.integer 1, text "y"], [.integer 2, text "z"]]

/-- The ORDER BY term on the column 0. -/
def byFirst : List SortTerm := [{ key := .expression (.column 0) }]

/-- The tie group of {name}`tied` in the reversed order. -/
def tieReversed : List (List Record) :=
  [[([text "y"], [.integer 1]), ([text "x"], [.integer 1])]]

/-- {lit}`SELECT c1 ORDER BY c0 LIMIT 1`. -/
def firstOne : Query := block none byFirst 0 (some 1)

-- LIMIT 1 cuts the tie: each member of the tie is permitted.
example : firstOne.results context tied = [[text "x"]] := by decide +kernel
example : firstOne.results context tied { ties := tieReversed } = [[text "y"]] := by
  decide +kernel
example : firstOne.orderTail.meaning (firstOne.orderTail.form (found firstOne tied))
    [Bag.ofList [[text "x"]]] :=
  permits _ _ (none, []) [[[text "x"]]] (by decide +kernel) (by decide +kernel)
example : firstOne.orderTail.meaning (firstOne.orderTail.form (found firstOne tied))
    [Bag.ofList [[text "y"]]] :=
  permits _ _ (none, tieReversed) [[[text "y"]]] (by decide +kernel) (by decide +kernel)
example : firstOne.orderTailCertainty.test (found firstOne tied) = false := by decide +kernel

/-- {lit}`SELECT c1 ORDER BY c0 OFFSET 1`. -/
def skipOne : Query := block none byFirst 1 none

-- OFFSET 1 cuts the tie: either member of the tie comes before 'z'.
example : skipOne.results context tied = [[text "y"], [text "z"]] := by decide +kernel
example : skipOne.orderTail.meaning (skipOne.orderTail.form (found skipOne tied))
    [Bag.ofList [[text "y"]], Bag.ofList [[text "z"]]] :=
  permits _ _ (none, []) [[[text "y"]], [[text "z"]]] (by decide +kernel) (by decide +kernel)
example : skipOne.orderTail.meaning (skipOne.orderTail.form (found skipOne tied))
    [Bag.ofList [[text "x"]], Bag.ofList [[text "z"]]] :=
  permits _ _ (none, tieReversed) [[[text "x"]], [[text "z"]]] (by decide +kernel)
    (by decide +kernel)
example : skipOne.orderTailCertainty.test (found skipOne tied) = false := by decide +kernel

/-- {lit}`SELECT c1 ORDER BY c0` without LIMIT. -/
def allOrdered : Query := block none byFirst 0 none

/-- The rows {lit}`'x'` and {lit}`'y'` of {name}`tied`, which tie on the column 0. -/
def fullTie : List (List Value) := [[.integer 1, text "x"], [.integer 1, text "y"]]

-- A full tie without LIMIT gives one ranking: the certainty test is true.
example : allOrdered.orderTailCertainty.test (found allOrdered fullTie) = true := by
  decide +kernel
example : ND.Certain (allOrdered.orderTail.meaning
    (allOrdered.orderTail.form (found allOrdered fullTie))) :=
  allOrdered.orderTailCertainty.certain allOrdered.orderTail_lawful (by decide +kernel)
-- The reversed arrangement runs to one group with the same rows: the same ranked result.
example : allOrdered.orderTail.stepWith (found allOrdered fullTie) (none, tieReversed) =
    [[[text "y"], [text "x"]]] := by decide +kernel

end Belay.Sqlite.Model.Resolved.OrderStepExamples
