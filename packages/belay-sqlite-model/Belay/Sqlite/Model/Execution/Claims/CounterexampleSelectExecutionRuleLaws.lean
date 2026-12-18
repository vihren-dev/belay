module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
import Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.CounterexampleOutputResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.Claims.SelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.State.Output

public section

set_option doc.verso true

/-! The execution rule of a SELECT (ADR 0027, D5): the output of the step of a query statement
that the model describes, with no fault and a bound window, is the output of every result that
the model permits ({name}`Belay.Sqlite.Model.Resolved.Query.possibleResults`). Its premises are the
readiness conditions of the step: the source rows, no possible fault of the source or of a
nested subquery, and a run without mismatch, overflow or fault. A pure-value proof cannot drop
them: {name}`Belay.Sqlite.Model.Resolved.Query.outputOn_clean` alone permits a possible fault. -/

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

/-- For every bound query, context, rows and property of a ranked result: the output of the
results that the query permits ({name}`Output.ofResults`) returns a result with the property
({name}`Output.returnsResult`) exactly when every result that the query permits has the property.
Proof sketch: {name}`Output.returnsResult_ofResults`; the query permits at least one result
({name}`Resolved.Query.possibleResults_ne_nil`), and each result is in canonical form
({name}`Resolved.Query.canon_of_mem_possibleResults`). -/
theorem Resolved.Query.returnsResult_possible (bound : Resolved.Query) (context : Resolved.EvalContext)
    (rows : List (List Value)) (property : Bags.Ranked (List Value) → Prop) :
    (Belay.Sqlite.Model.Output.ofResults (bound.possibleResults context rows)).returnsResult
        permits property ↔
      ∀ result ∈ bound.possibleResults context rows, property result := by
  rw [Output.returnsResult_ofResults, and_iff_right (Resolved.Query.possibleResults_ne_nil _ _ _)]
  constructor
  · intro each result member
    have holds := each result member
    rwa [Resolved.Query.canon_of_mem_possibleResults member] at holds
  · intro each result member
    rw [Resolved.Query.canon_of_mem_possibleResults member]
    exact each result member

end Belay.Sqlite.Model
