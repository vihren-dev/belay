import Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import Belay.Sqlite.Model.Schema.Dispatch.Execution
import Belay.Sqlite.Model.Schema.Dispatch.QueryReadiness

set_option doc.verso true

/-! Laws of the readiness check of a query ({name}`Belay.Sqlite.Model.Resolved.Query.readiness`):
the effect of a query is the error of its run, a query that is not compound and not an aggregate
query does not overflow, and a check that does not refuse rules out a fault of the source rows.
The definitions are in {lit}`QueryReadiness.lean`, which gives them independently of these
proofs. -/

namespace Belay.Sqlite.Model.Resolved

/-- For each database, source rows and run: the effect of the query ({name}`queryEffect`) is the
error of the run ({name}`QueryRun.error`) with the database, or the database when the run has no
error. So the readiness laws, which speak of {name}`QueryRun.error`, speak of the error that the
statement gives. Proof sketch: both definitions test the same flags in the same order. -/
theorem queryEffect_eq_error (database : Database) (source : SourceRows) (run : QueryRun) :
    queryEffect database (some (source, run)) =
      match run.error with
      | some error => .error (error, database)
      | none => .ok database := by
  unfold queryEffect QueryRun.error
  cases m : run.mismatch <;> cases o : run.overflow <;> cases f : run.fault <;> simp [m, o, f]

/-- For each context, query that is not compound and not an aggregate query, and source rows: the
overflow of the query ({name}`Query.overflowOn`) is {lean}`some false`. Proof sketch: the bound
query keeps the aggregate flag ({name}`Query.bindWindow_some`). -/
theorem Query.overflowOn_of_not_aggregate {context : EvalContext} {query : Query}
    (single : query.compound = none) (aggregate : query.aggregate = false)
    (rows : List (List Value)) : query.overflowOn context rows = some false := by
  unfold Query.overflowOn
  rw [single]
  cases window : query.bindWindow context.parameters with
  | none => rfl
  | some bound =>
    obtain ⟨_, _, shape⟩ := Query.bindWindow_some context.parameters query bound window
    subst shape
    simp [Query.overflowOutcome, aggregate]

/-- For each context, query, source rows and run on which the readiness check
({name}`Query.readinessWith`) does not refuse: the source rows have the fault
{lean}`Fault.none`, and the fault of the run is not {lean}`Fault.may`. Proof sketch: the first
branch of {name}`Query.readinessWith` refuses when the source has a fault or the run has the fault
{lean}`Fault.may`; an answer that is not {lit}`refused` rules out that branch, which gives both
facts. -/
theorem Query.readinessWith_ne_refused {context : EvalContext} {query : Query}
    {source : SourceRows} {run : QueryRun} (ready : query.readinessWith context source run ≠
      .refused) :
    source.fault = .none ∧ run.fault ≠ .may := by
  unfold Query.readinessWith at ready
  by_cases refused : (source.fault != .none || run.fault == .may) = true
  · simp only [refused, ↓reduceIte, ne_eq, not_true_eq_false] at ready
  · simpa using refused

end Belay.Sqlite.Model.Resolved
