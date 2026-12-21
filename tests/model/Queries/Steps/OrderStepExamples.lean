import Belay.Sqlite.Model.Queries.Steps.BlockCertainty

import Belay.Sqlite.Model.Bags.NDOrder

set_option doc.verso true

/-! DISTINCT compares visible cells, then ORDER BY partitions records by sort key.
A window that cuts a tie permits different rows from that tie. -/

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

/-- On any noncompound block, a valid certificate gives a permitted ranking. A list of
tie groups describes that ranking when their bags are the evaluator's result.
Proof sketch: apply block soundness and substitute the computed ranking. -/
private theorem permits (query : Query) (rows : GroupRows) (c : BlockCertificate)
    (run : List (List (List Value))) (simple : query.compound = none)
    (valid : c.valid context query rows = true)
    (actual : query.rankedResults context rows c = run.map Bag.ofList) :
    query.blockMeaning context (Bag.ofList rows) (run.map Bag.ofList) :=
  actual ▸ Query.blockMeaning_of_valid simple ((BlockCertificate.valid_iff ..).mp valid)

/-- The rows {lit}`'a'` and {lit}`'A'` in the column 1, equal under NOCASE. -/
def lettersCase : List (List Value) := [[.integer 1, text "a"], [.integer 1, text "A"]]

/-- {lit}`SELECT DISTINCT c1 COLLATE NOCASE`. -/
def distinctNocase : Query := block (some [.nocase]) [] 0 none

-- The default choice keeps 'a'; the arrangement 'A', 'a' keeps 'A'. Both are permitted.
example : distinctNocase.results context lettersCase = [[text "a"]] := by decide +kernel
example : distinctNocase.blockMeaning context (Bag.ofList lettersCase) [Bag.ofList [[text "a"]]] :=
  permits _ _ {} [[[text "a"]]] rfl (by decide +kernel) (by decide +kernel)
example : distinctNocase.blockMeaning context (Bag.ofList lettersCase) [Bag.ofList [[text "A"]]] :=
  permits _ _ { distinct := some [([text "A"], []), ([text "a"], [])] } [[[text "A"]]] rfl
    (by decide +kernel)
    (by decide +kernel)
example : distinctNocase.results context lettersCase
    { distinct := some [([text "A"], []), ([text "a"], [])] } = [[text "A"]] := by decide +kernel
example : BlockCertificate.Valid context distinctNocase lettersCase
    { distinct := some [([text "A"], []), ([text "a"], [])] } := by decide +kernel
example : distinctNocase.blockCertain context lettersCase = false := by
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
example : firstOne.blockMeaning context (Bag.ofList tied)
    [Bag.ofList [[text "x"]]] :=
  permits _ _ {} [[[text "x"]]] rfl (by decide +kernel) (by decide +kernel)
example : firstOne.blockMeaning context (Bag.ofList tied)
    [Bag.ofList [[text "y"]]] :=
  permits _ _ { ties := tieReversed } [[[text "y"]]] rfl (by decide +kernel) (by decide +kernel)
example : firstOne.blockCertain context tied = false := by decide +kernel

/-- {lit}`SELECT c1 ORDER BY c0 OFFSET 1`. -/
def skipOne : Query := block none byFirst 1 none

-- OFFSET 1 cuts the tie: either member of the tie comes before 'z'.
example : skipOne.results context tied = [[text "y"], [text "z"]] := by decide +kernel
example : skipOne.blockMeaning context (Bag.ofList tied)
    [Bag.ofList [[text "y"]], Bag.ofList [[text "z"]]] :=
  permits _ _ {} [[[text "y"]], [[text "z"]]] rfl (by decide +kernel) (by decide +kernel)
example : skipOne.blockMeaning context (Bag.ofList tied)
    [Bag.ofList [[text "x"]], Bag.ofList [[text "z"]]] :=
  permits _ _ { ties := tieReversed } [[[text "x"]], [[text "z"]]] rfl (by decide +kernel)
    (by decide +kernel)
example : skipOne.blockCertain context tied = false := by decide +kernel

/-- {lit}`SELECT c1 ORDER BY c0` without LIMIT. -/
def allOrdered : Query := block none byFirst 0 none

/-- The rows {lit}`'x'` and {lit}`'y'` of {name}`tied`, which tie on the column 0. -/
def fullTie : List (List Value) := [[.integer 1, text "x"], [.integer 1, text "y"]]

-- A full tie without LIMIT gives one ranking: the certainty test is true.
example : allOrdered.blockCertain context fullTie = true := by
  decide +kernel
example : ND.Certain (allOrdered.blockMeaning context (Bag.ofList fullTie)) :=
  ⟨_, Query.blockCertain_meaning (by decide +kernel)⟩

/-- Reversing the full tie changes the order of the rows within the same ranked result. -/
example : allOrdered.results context fullTie { ties := tieReversed } =
    [[text "y"], [text "x"]] := by decide +kernel

/-- DISTINCT sees the visible column under NOCASE. ORDER BY compares the hidden first
column. OFFSET and LIMIT can therefore cut a tie formed by the chosen representatives. -/
private def cutDistinct : Query := block (some [.nocase]) byFirst 1 (some 1)

/-- The two spellings have different hidden keys. The uppercase spelling ties with B. -/
private def hidden : GroupRows :=
  [[.integer 0, text "a"], [.integer 1, text "A"], [.integer 1, text "B"]]

/-- The default representative sorts before B, so the window takes B. -/
example : cutDistinct.blockMeaning context (Bag.ofList hidden) [Bag.ofList [[text "B"]]] :=
  permits _ _ {} [[[text "B"]]] rfl (by decide +kernel) (by decide +kernel)

/-- Choose uppercase A, then place B before it within their tie. The same window takes A. -/
example : cutDistinct.blockMeaning context (Bag.ofList hidden) [Bag.ofList [[text "A"]]] :=
  permits _ _
    { distinct := some [([text "A"], [.integer 1]), ([text "a"], [.integer 0]),
        ([text "B"], [.integer 1])],
      ties := [[([text "B"], [.integer 1]), ([text "A"], [.integer 1])]] }
    [[[text "A"]]] rfl
    (by decide +kernel) (by decide +kernel)

end Belay.Sqlite.Model.Resolved.OrderStepExamples
