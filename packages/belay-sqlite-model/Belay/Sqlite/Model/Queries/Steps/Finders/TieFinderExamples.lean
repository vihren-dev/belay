import Belay.Sqlite.Model.Queries.Steps.Finders.BlockFinder
import Belay.Sqlite.Model.Queries.Steps.OrderStepExamples

set_option doc.verso true

/-!
# Examples of the finders of the tie groups that the window cuts

The kernel evaluates the finder of {lit}`SELECT c1 ORDER BY c0 LIMIT 4 OFFSET 1` over three tie
groups of two rows each: {lit}`'a'` and {lit}`'b'`, {lit}`'c'` and {lit}`'d'`, {lit}`'e'` and
{lit}`'f'`. In the default order the window takes {lit}`'b'`, {lit}`'c'`, {lit}`'d'` and
{lit}`'e'`, so OFFSET cuts the first group and LIMIT cuts the third. The result
{lit}`'a'`, {lit}`'c'`, {lit}`'d'`, {lit}`'f'` needs another order in both cut groups.

- The candidates arrange only the two cut groups, both together: four tie arrangements, the last
  of which arranges both groups. The second group, which the window takes fully, gets none.
- The decoder reads the arrangement of both cut groups from the result rows, so the search finds
  the certificate with its first proposal.
- With {lit}`LIMIT ? OFFSET ?` and the values {lit}`4` and {lit}`1`, the finders read the bound
  window and give the same proposals.
-/

namespace Belay.Sqlite.Model.TieFinderExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved
open Belay.Sqlite.Model.Certificates Belay.Sqlite.Model.Resolved.OrderStepExamples

/-- The source rows: the keys {lit}`1`, {lit}`2` and {lit}`3`, each with two letters. -/
def threePairs : List (List Value) :=
  [[.integer 1, text "a"], [.integer 1, text "b"], [.integer 2, text "c"], [.integer 2, text "d"],
    [.integer 3, text "e"], [.integer 3, text "f"]]

/-- {lit}`SELECT c1 ORDER BY c0 LIMIT 4 OFFSET 1`. -/
def middleWindow : Query := block none byFirst 1 (some 4)

/-- The record of a letter with its key. -/
def letter (key : Int) (string : String) : Record := ([text string], [.integer key])

/-- The tie arrangement of both cut groups that the result {lit}`outerLetters` needs: {lit}`'b'`
before {lit}`'a'`, and {lit}`'f'` before {lit}`'e'`. -/
def bothCut : List (List Record) := [[letter 1 "b", letter 1 "a"], [letter 3 "f", letter 3 "e"]]

/-- The result {lit}`'a'`, then {lit}`'c'` and {lit}`'d'` in either order, then {lit}`'f'`. -/
def outerLetters : Ranked (List Value) :=
  [Bag.ofList [[text "a"]], Bag.ofList [[text "c"], [text "d"]], Bag.ofList [[text "f"]]]

-- The candidates are the default order, each cut group arranged alone, and both arranged.
example : ((middleWindow.finderOn context).candidates threePairs).toList =
    [{}, { ties := [[letter 3 "f", letter 3 "e"]] }, { ties := [[letter 1 "b", letter 1 "a"]] },
      { ties := bothCut }] := by decide +kernel

-- The decoder reads both cut groups from the result rows, and the first proposal passes.
example : (middleWindow.finderOn context).search Prod.fst sameCanon threePairs outerLetters 1 =
    .found { ties := bothCut } := by decide +kernel

/-- {lit}`SELECT c1 ORDER BY c0 LIMIT ? OFFSET ?`, with the parameter {lit}`1` for the limit and
the parameter {lit}`2` for the offset. Its literal window is {lit}`OFFSET 0` without a limit. -/
def parameterWindow : Query :=
  { middleWindow with
    limit := none, offset := 0, limitParameter := some 1, offsetParameter := some 2 }

/-- The context of {name}`context` with the values {lit}`4` and {lit}`1` for the parameters. -/
def limitFour : EvalContext := { context with parameters := [.integer 4, .integer 1] }

-- The finders read the window that the value binds: the candidates of the literal window.
example : ((parameterWindow.finderOn limitFour).candidates threePairs).toList =
    ((middleWindow.finderOn context).candidates threePairs).toList := by decide +kernel

-- The decoder reads both cut groups of the bound window from the result rows.
example : (parameterWindow.finderOn limitFour).search Prod.fst sameCanon threePairs outerLetters 1 =
    .found { ties := bothCut } := by decide +kernel

end Belay.Sqlite.Model.TieFinderExamples
