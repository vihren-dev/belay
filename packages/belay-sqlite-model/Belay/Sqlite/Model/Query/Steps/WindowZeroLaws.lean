module

public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
import Belay.Sqlite.Model.Bags.CanonicalLaws
import Belay.Sqlite.Model.Bags.WindowResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty

public section

set_option doc.verso true

/-!
# A window that keeps no row

With {lit}`LIMIT 0` the window of OFFSET and LIMIT keeps no row, whatever the order of the rows
and whatever SQLite chooses before the window: the meaning of the block permits only the empty
result ({lit}`Query.blockMeaning_of_limit_zero`), and the list of the results of the
evaluator is the empty result only ({lit}`Query.possibleResults_of_limit_zero`). The test
{lit}`Query.windowEmpty` reads the bound {lit}`LIMIT` ({lit}`Query.boundLimit`), so it also holds
for {lit}`LIMIT ?` with the value 0.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For each context and query without a {lit}`LIMIT` parameter: the window keeps no row
({name}`Query.windowEmpty`) exactly when the {lit}`LIMIT` is 0. Proof sketch: without a parameter,
the bound {lit}`LIMIT` ({name}`Query.boundLimit`) is the literal {lit}`LIMIT`. -/
theorem Query.windowEmpty_literal (context : EvalContext) {query : Query}
    (literal : query.limitParameter = none) :
    query.windowEmpty context = (query.limit == some 0) := by
  simp [Query.windowEmpty, Query.boundLimit, literal]

/-- For each context, query, query {lit}`bound` that {name}`Query.bindWindow` gives for it with the
values of the context: the window of {lit}`bound` keeps no row exactly when the window of the
query keeps no row ({name}`Query.windowEmpty`). Proof sketch: {lit}`bound` has the bound
{lit}`LIMIT` of the query as its literal {lit}`LIMIT`. -/
theorem Query.windowEmpty_bound {context : EvalContext} {query bound : Query}
    (found : query.bindWindow context.parameters = some bound) :
    bound.windowEmpty context = query.windowEmpty context := by
  simp only [Query.bindWindow, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
  obtain ⟨limit, bound_limit, offset, -, rfl⟩ := found
  have literal : ({ query with limit, offset, limitParameter := none, offsetParameter := none } :
      Query).boundLimit context.parameters = some limit := rfl
  rw [Query.windowEmpty, Query.windowEmpty, literal, bound_limit]

/-- For each context, query with {lit}`LIMIT 0`, and source rows: the list of the results of the
evaluator ({name}`Query.possibleResults`) is the empty result only. Proof sketch:
{name}`Ranked.windowResults_zero`. -/
theorem Query.possibleResults_of_limit_zero (context : EvalContext) {query : Query}
    (rows : List (List Value)) (zero : query.limit = some 0) :
    query.possibleResults context rows = [[]] := by
  rw [Query.possibleResults, zero, Ranked.windowResults_zero]
  simp only [List.map_cons, List.map_nil, Ranked.canon_nil]

end Belay.Sqlite.Model.Resolved
