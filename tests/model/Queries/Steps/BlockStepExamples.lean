import Belay.Sqlite.Model.Queries.Steps.BlockCertainty

set_option doc.verso true

/-!
# Examples of the meaning of one query block

The kernel checks the block relation ({lit}`Query.blockMeaning`) on one aggregate query with a tie:
{lit}`SELECT c0, count(*) GROUP BY c0 ORDER BY 2 LIMIT 1` over the rows {lit}`'x'` and
{lit}`'y'`. Both groups have the count 1, so they tie, and {lit}`LIMIT 1` takes either group.

- The default certificate gives {lit}`'x'`, and a certificate with the reversed tie gives
  {lit}`'y'`. Both certificates are valid, both ranked results are permitted
  ({lit}`Query.meaningOn_rankedRun`), and the two results are different.
- The sample is a permitted result, and the rows of the run are an arrangement of it
  ({lit}`Query.sample_on`).
- The certainty test of the block ({lit}`Query.blockCertain`) is false.
-/

namespace Belay.Sqlite.Model.BlockStepExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved

/-- The TEXT value of a string. -/
def text (string : String) : Value := .text string.toUTF8.toList

/-- The context of the examples: no parameter and no subquery. -/
def context : EvalContext := .plain 0

/-- {lit}`SELECT c0, count(*) GROUP BY c0 ORDER BY 2 LIMIT 1`, without {lit}`FROM` sources and
without {lit}`WHERE`. -/
def countOrdered : Query :=
  { sources := [], filter := none, aggregate := true, groupBy := [(.column 0, .binary)],
    columns := [.scalar (.column 0), .aggregate .countRows], names := ["c", "n"],
    orderBy := [{ key := .output 1 }], offset := 0, limit := some 1 }

/-- The source rows {lit}`'x'` and {lit}`'y'`: two groups with the count 1. -/
def named : List (List Value) := [[text "x"], [text "y"]]

/-- The certificate that arranges the tie of the two records with {lit}`'y'` first. -/
def yFirst : BlockCertificate :=
  { ties := [[([text "y", .integer 1], [.integer 1]), ([text "x", .integer 1], [.integer 1])]] }

/-- The sample reads the group of {lit}`'x'`. -/
example : (countOrdered.run context named).rows = [[text "x", .integer 1]] := by decide +kernel

/-- The certificate {name}`yFirst` reads the group of {lit}`'y'`. -/
example : (countOrdered.run context named yFirst).rows = [[text "y", .integer 1]] := by
  decide +kernel

/-- The certificate {name}`yFirst` is valid, and no run of the two certificates fails: no fault,
no overflow and no mismatch. -/
example : yFirst.Valid context countOrdered named ∧
    (countOrdered.run context named yFirst).fault = .none ∧
    (countOrdered.run context named yFirst).overflow = false ∧
    (countOrdered.run context named yFirst).mismatch = false ∧
    (countOrdered.run context named {}).fault = .none ∧
    (countOrdered.run context named {}).overflow = false ∧
    (countOrdered.run context named {}).mismatch = false := by decide +kernel

/-- The meaning permits the ranked result of the default certificate. -/
example : countOrdered.meaningOn context (Bag.ofList named)
    (countOrdered.rankedRun context named {}) :=
  Query.meaningOn_rankedRun rfl (by decide +kernel)
    (BlockCertificate.valid_default context countOrdered named)

/-- The meaning permits the ranked result of {name}`yFirst`. -/
example : countOrdered.meaningOn context (Bag.ofList named)
    (countOrdered.rankedRun context named yFirst) :=
  Query.meaningOn_rankedRun rfl (by decide +kernel) (by decide +kernel)

/-- The two permitted ranked results are different. -/
example : countOrdered.rankedRun context named {} ≠ countOrdered.rankedRun context named yFirst :=
  by decide +kernel

/-- The sample: the meaning permits a result of which the rows of the default run are an
arrangement. -/
example : ∃ result, countOrdered.meaningOn context (Bag.ofList named) result ∧
    result.arrange (countOrdered.run context named {}).rows :=
  Query.sample_on rfl (by decide +kernel)

/-- The certainty test of the block is false: more than one result is permitted. -/
example : countOrdered.blockCertain context named = false := by decide +kernel

end Belay.Sqlite.Model.BlockStepExamples
