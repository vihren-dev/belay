import Belay.Sqlite.Model.Queries.Steps.Finders.BlockFinderExamples

set_option doc.verso true

/-!
# Examples of the lazy proposals of the finders of a block

Compiled code evaluates searches with the limit {lit}`1` over twelve source rows of one tie group.
The finders could propose each of the 479,001,600 permutations of the twelve rows. Each search
finds its certificate with the first proposal, and the proposals are lazy ({lit}`Proposals`), so
the search builds none of these permutations and ends fast:

- {lit}`SELECT DISTINCT c1 LIMIT 1`: the candidates arrange the records before {lit}`DISTINCT`.
  The search does not build these permutations; it builds the twelve tie arrangements of the
  first arrangement before {lit}`DISTINCT`, one for each record that {lit}`LIMIT` can take.
- {lit}`SELECT group_concat(c1)` with the rows in reverse order: the decoder reads the
  arrangement, and the changes of the readers arrange the rows of the call.

A kernel example shows that the lazy permutations have the order of the strict ones, and a
compiled search reads the first permutation of 2000 numbers fast.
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

#guard (firstDistinct.finderOn context).search Prod.fst sameCanon twelveRows
    [Bag.ofList [[text "a"]]] 1 == .found {}

/-- {lit}`SELECT group_concat(c1)` over the source rows. -/
def concatLetters : Query := block [.aggregate (.groupConcat (.column 1) none)]

/-- The certificate whose result column reads the rows in reverse order. -/
def lettersReversed : BlockCertificate :=
  { groups := [(twelveRows, { columns := [(0, { rows := some twelveRows.reverse })] })] }

#guard (concatLetters.finderOn context).search Prod.fst sameCanon twelveRows
    [Bag.ofList [[text (String.intercalate "," twelveLetters.reverse)]]] 1 == .found lettersReversed

-- The lazy permutations have the order of `permutationsOf`.
example : (Proposals.permutations [1, 2, 3]).toList = permutationsOf [1, 2, 3] := by decide +kernel

-- The first permutation of 2000 numbers takes a number of steps that grows with the length of the
-- list. An insertion that made each position of a list at once would take about a billion steps.
#guard (Proposals.permutations (List.range 2000)).search (fun _ => true) 1 ==
  .found (List.range 2000)

end Belay.Sqlite.Model.LazyFinderExamples
