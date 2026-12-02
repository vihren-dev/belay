import Belay.Sqlite.Model.Queries.Evaluation.SettledRun

set_option doc.verso true

/-!
# Laws of the run for the readers that refuse an uncertain DISTINCT

The settled run ({name}`Belay.Sqlite.Model.Resolved.Query.settledRun`) is the run when the
DISTINCT is settled, it keeps the overflow and the mismatch of the run, and for a query that is
not compound it is the run that its readers read before the meaning covered {lit}`SELECT
DISTINCT`. The definitions are in {lit}`SettledRun.lean`, which has no theorems, so that a run
reads them without these proofs.
-/

namespace Belay.Sqlite.Model.Resolved

/-- For each context, query that is not compound, source rows and query {lit}`bound` that the
window binds to with the values of the context: the DISTINCT is settled
({name}`Query.distinctSettled`) exactly when the test of the evaluator on {lit}`bound`
({name}`Query.distinctRecordsCertain`) holds. Proof sketch: unfold
{name}`Query.distinctSettled` and rewrite with the two premises; the test of {lit}`bound` stays. -/
theorem Query.distinctSettled_single {context : EvalContext} {query bound : Query}
    (rows : List (List Value)) (single : query.compound = none)
    (window : query.bindWindow context.parameters = some bound) :
    query.distinctSettled context rows = bound.distinctRecordsCertain context rows := by
  simp [Query.distinctSettled, single, window]

/-- For each context, query, source rows and certificate: when the DISTINCT is settled
({name}`Query.distinctSettled`), the settled run is the run ({name}`Query.run`). Proof sketch:
a settled DISTINCT makes {name}`Query.refusesDistinct` false, so {name}`Query.settledRun` keeps
the run. -/
theorem Query.settledRun_of_settled {context : EvalContext} {query : Query}
    {rows : List (List Value)} (settled : query.distinctSettled context rows = true)
    (certificate : BlockCertificate := {}) :
    query.settledRun context rows certificate = query.run context rows certificate := by
  simp [Query.settledRun, Query.refusesDistinct, settled]

/-- For each context, query, source rows and certificate: the settled run has the rows, the
overflow and the mismatch of the run ({name}`Query.run`). Only the fault can differ. -/
theorem Query.settledRun_parts (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) :
    (query.settledRun context rows certificate).rows = (query.run context rows certificate).rows ∧
      (query.settledRun context rows certificate).overflow =
        (query.run context rows certificate).overflow ∧
      (query.settledRun context rows certificate).mismatch =
        (query.run context rows certificate).mismatch := by
  unfold Query.settledRun
  dsimp only
  split <;> simp

/-- For each context, query that is not compound, source rows, certificate and query
{lit}`bound` that the window binds to with the values of the context: the settled run is the
result rows of {lit}`bound`; the fault {lean}`Fault.must` when {lit}`bound` certainly fails
({name}`Query.mustFail`), else {lean}`Fault.may` when it possibly fails ({name}`Query.mayFail`)
or its DISTINCT is uncertain ({name}`Query.distinctRecordsCertain`), else {lean}`Fault.none`;
the overflow of {name}`Query.fails`; and no mismatch. This is the run that each reader of
{name}`Query.settledRun` read before the meaning covered {lit}`SELECT DISTINCT`. Proof sketch:
rewrite the run with {lit}`bound` ({name}`Query.distinctSettled`), then split on the certain
failure, the possible failure and the DISTINCT test. -/
theorem Query.settledRun_single (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate := {}) {bound : Query}
    (single : query.compound = none) (window : query.bindWindow context.parameters = some bound) :
    query.settledRun context rows certificate =
      { rows := bound.results context rows certificate,
        fault := if bound.mustFail context rows then .must
          else if bound.mayFail context rows || !bound.distinctRecordsCertain context rows then .may
          else .none,
        overflow := bound.fails context rows certificate, mismatch := false } := by
  simp only [Query.settledRun, Query.refusesDistinct, Query.run, Query.distinctSettled, single,
    window]
  cases bound.mustFail context rows <;> cases bound.mayFail context rows <;>
    cases bound.distinctRecordsCertain context rows <;> simp

end Belay.Sqlite.Model.Resolved
