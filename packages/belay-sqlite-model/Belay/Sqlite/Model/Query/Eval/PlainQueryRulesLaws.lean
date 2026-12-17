module

import Belay.Sqlite.Model.Bags.SampleLaws
import Belay.Sqlite.Model.Bags.SliceLaws
import Belay.Sqlite.Model.Bags.UnorderedLaws
import all Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryLaws
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.SelectWindowRulesLaws
import all Belay.Sqlite.Model.Query.Eval.Subqueries
import all Belay.Sqlite.Model.Query.Steps.WindowZeroLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.Subqueries
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! The result and errors of SELECT queries without fallible calls. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every context and condition whose evaluation over the row with no cells has no fault, every
expression of {lit}`SELECT 1 WHERE c` has none: the condition, and the literal 1. Proof sketch:
{name}`Query.selectOneWhere_expressions`; a literal has no fault. -/
theorem Query.selectOneWhere_faultless (context : EvalContext) (condition : Expr)
    (none : (condition.evaluate context []).2 = .none) :
    ∀ expression ∈ (Query.selectOneWhere condition).expressions, (expression.evaluate context []).2 = .none := by
  intro expression member
  rw [Query.selectOneWhere_expressions] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact none
  · simp only [List.mem_singleton] at member
    subst member
    exact Expr.literal_fault ..

/-- Whole window rule: for every context, query without {lit}`OFFSET`, rows and choice of complete
rows, the window without {lit}`LIMIT` is certain ({name}`Query.windowCertain`): it cuts nowhere.
Proof sketch: the cut at the start is certain ({name}`certainCut`), and no limit adds a cut. -/
theorem Query.windowCertain_whole (context : EvalContext) {query : Query} (noOffset : query.offset = 0)
    (rows : List (List Value)) (wholeRows : Bool) : query.windowCertain context rows none wholeRows = true := by
  simp [Query.windowCertain, noOffset, certainCut]

/-- Unordered result rule: for every context, query without {lit}`ORDER BY`, {lit}`OFFSET` and
{lit}`LIMIT`, and rows, the only result that the model permits ({name}`Query.possibleResults`) is
one bag of its result rows ({name}`Query.results`), in canonical form
({name}`Bags.Ranked.canon`). The query may aggregate, group or have {lit}`DISTINCT`. Proof sketch:
the comparison holds for every pair, so {name}`Bags.Ranked.unordered_results` applies. -/
theorem Query.possibleResults_unordered (context : EvalContext) {query : Query} (unordered : query.orderBy = [])
    (noOffset : query.offset = 0) (noLimit : query.limit = none) (rows : List (List Value)) :
    query.possibleResults context rows = [Bags.Ranked.canon [Bags.Bag.ofList (query.results context rows)]] := by
  have always : ∀ a b, query.recordOrder a b = true := by simp [Query.recordOrder, unordered, compareSort]
  have sorted : Bags.stableSort query.recordOrder (query.uniqueRecords context rows) = query.uniqueRecords context rows :=
    stableSort_of_total _ always _
  have results : query.results context rows = (query.uniqueRecords context rows).map Prod.fst := by
    rw [Query.results_slice, sorted]
    simp [noOffset, noLimit, Bags.slice_none]
  unfold Query.possibleResults Query.tieGroupRows
  rw [results, noOffset, noLimit]
  exact Bags.Ranked.unordered_results _ always Prod.fst _

end Belay.Sqlite.Model.Resolved
