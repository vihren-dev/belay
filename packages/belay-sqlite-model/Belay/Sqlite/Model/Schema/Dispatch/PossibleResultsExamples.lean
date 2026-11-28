import Belay.Sqlite.Model.Schema.Dispatch.Examples
import Belay.Sqlite.Model.Queries.Evaluation.PossibleResultsExamples
import Belay.Sqlite.Model.Schema.Dispatch.SqlAdvance
import Belay.Sqlite.Model.Shared.Execution.Output

set_option doc.verso true

/-! Examples of the results that SQLite may give (ADR 0018, D6), each checked by the kernel: the
guide's row order cases, a window that cuts one or two tie groups, the guide's pagination with
equal priorities, and {lit}`DISTINCT` and {lit}`GROUP BY` with {lit}`LIMIT`. -/

namespace Belay.Sqlite.Model.PossibleResultsExamples

open Belay.Sqlite.Model Syntax Resolution.Examples

/-- The results that SQLite may give for the last statement of the script, a query, after the
statements before it from the empty catalog. -/
def possible (script : List Syntax.Statement) : Option (List (Bags.Ranked (List Value))) :=
  match (statements (migration [] script)).reverse with
  | (.query query subqueries) :: earlier =>
    let database := (runSql (bindValues earlier.reverse []) {}).database
    query.possibleOn 0 {} [] database subqueries
  | (.createTable ..) :: _ | (.createView ..) :: _ | (.createIndex ..) :: _ | (.createTrigger ..) :: _ | (.addColumn ..) :: _ | (.rewrite _) :: _ | (.dropColumn ..) :: _ | (.drop ..) :: _
  | .begin :: _ | .commit :: _ | .rollback :: _ | (.insert ..) :: _ | (.upsert ..) :: _ | (.insertSelect ..) :: _ | (.update ..) :: _
  | (.delete ..) :: _ | (.prepareError _) :: _ | (.setting ..) :: _ | [] => none

/-- The output of the last query of the script ({Lean.Doc.name}`Output.ofResults` of
{Lean.Doc.name}`possible`). -/
def outputOf (script : List Syntax.Statement) : Option Output := (possible script).map Output.ofResults

-- Without ORDER BY, one result: the bag of ada and bob.
example : outputOf (customers ++ [selectT [name "name"]]) = some (Output.bag [[textValue "bob"], [textValue "ada"]]) := by
  decide +kernel
-- LIMIT 1 without ORDER BY: ada or bob.
example : outputOf (customers ++ [selectT [name "name"] [] (some 1)]) =
    some (Output.oneOf [orderedResult [[textValue "ada"]], orderedResult [[textValue "bob"]]]) := by decide +kernel
-- When every choice gives the same rows, one result.
example : outputOf (customers ++ [selectT [.numeric "1"] [] (some 1)]) = some (Output.ordered [[.integer 1]]) := by
  decide +kernel
-- ORDER BY with ties: the tied rows as one bag.
example : outputOf (customers ++ [selectT [name "name"] [ascending "p"]]) =
    some (Output.bag [[textValue "ada"], [textValue "bob"]]) := by decide +kernel
-- Probe P0 of the experiment for bag results: the query without ORDER BY and the query with the
-- tied ORDER BY p give equal outputs, one group of ada and bob, and ORDER BY name gives two
-- groups, ada then bob. Native SQLite gives bob, ada for the first two queries and ada, bob for
-- the third (OutputPermitsExamples checks that the outputs permit these lists).
example : outputOf (customers ++ [selectT [name "name"]]) = outputOf (customers ++ [selectT [name "name"] [ascending "p"]]) ∧
    outputOf (customers ++ [selectT [name "name"] [ascending "p"]]) =
      some (.rows [Bags.Bag.ofList [[textValue "ada"], [textValue "bob"]]]) ∧
    outputOf (customers ++ [selectT [name "name"] [ascending "name"]]) =
      some (.rows [Bags.Bag.ofList [[textValue "ada"]], Bags.Bag.ofList [[textValue "bob"]]]) := by
  decide +kernel

-- OFFSET 1 LIMIT 1 in one group of three: any of the three.
example : outputOf (jobs ++ [selectT [name "name"] [ascending "p"] (some 1) (some 1)]) =
    some (Output.oneOf [orderedResult [[textValue "a"]], orderedResult [[textValue "b"]], orderedResult [[textValue "c"]]]) := by decide +kernel
-- OFFSET 2 LIMIT 2 over two groups: one of the first group, then d.
example : outputOf (jobs ++ [selectT [name "name"] [ascending "p"] (some 2) (some 2)]) =
    some (Output.oneOf [orderedResult [[textValue "a"], [textValue "d"]], orderedResult [[textValue "b"], [textValue "d"]],
      orderedResult [[textValue "c"], [textValue "d"]]]) := by
  decide +kernel
-- Pagination: pages 0 and 1 of size 2 over ties may share a row, as page 1 may give a again.
#guard ((possible (jobs ++ [selectT [name "name"] [ascending "p"] (some 2) (some 2)])).getD []).any
  fun result => (sampleRows result).contains [textValue "a"]
#guard ((possible (jobs ++ [selectT [name "name"] [ascending "p"] (some 2) none])).getD []).any
  fun result => (sampleRows result).contains [textValue "a"]
-- DISTINCT and GROUP BY with LIMIT: the distinct priorities, or the groups, one of two.
example : outputOf (jobs ++ [selectT [name "p"] [] (some 1) none [] true]) =
    some (Output.oneOf [orderedResult [[.integer 1]], orderedResult [[.integer 2]]]) := by
  decide +kernel
example : outputOf (jobs ++ [selectT [name "p"] [] (some 1) none [name "p"]]) =
    some (Output.oneOf [orderedResult [[.integer 1]], orderedResult [[.integer 2]]]) := by
  decide +kernel

end Belay.Sqlite.Model.PossibleResultsExamples
