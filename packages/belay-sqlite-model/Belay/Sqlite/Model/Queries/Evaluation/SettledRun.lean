import Belay.Sqlite.Model.Queries.Evaluation.QueryRun

set_option doc.verso true

/-!
# The run of a query for the readers that refuse an uncertain DISTINCT

The run of a query ({lit}`Query.run`) gives no fault when the records that {lit}`SELECT DISTINCT`
keeps depend on SQLite's plan: the meaning of the block permits each kept record (ADR 0035, D4).
The readers of a run that the meaning does not cover yet keep the refusal of today (ADR 0035,
D5, "Writes keep their refusals", and D11): {lit}`INSERT … SELECT`, a subquery (also a derived
source, a CTE, a view and a term of a compound) and the query step of a trigger program. They
read {lit}`Query.settledRun`, which adds the fault {lit}`Fault.may` for such a DISTINCT. A query
statement that the meaning does not cover reads the same test ({lit}`Query.distinctSettled`) in
its support check.
-/

namespace Belay.Sqlite.Model.Resolved

/-- Whether the records that {lit}`SELECT DISTINCT` keeps over the source rows {lit}`rows` are the
same in each order in which SQLite may read them: the test of the evaluator
({name}`Query.distinctRecordsCertain`) on the query with its window bound to the values of the
context ({name}`Query.bindWindow`). It is {lean}`true` for a compound query, whose own run does
not read the test, and for a window that does not bind. For example, it is {lean}`false` for
{lit}`SELECT DISTINCT c COLLATE NOCASE FROM t` over the values {lit}`'a'` and {lit}`'A'`. -/
def Query.distinctSettled (context : EvalContext) (query : Query) (rows : List (List Value)) :
    Bool :=
  match query.compound with
  | some _ => true
  | none => match query.bindWindow context.parameters with
    | none => true
    | some bound => bound.distinctRecordsCertain context rows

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

/-- Whether a reader that the meaning does not cover refuses the run {lit}`run` of a query over
the source rows {lit}`rows` for its DISTINCT: the run has no fault and the DISTINCT is not settled
({name}`Query.distinctSettled`). A run with the fault {lean}`Fault.must` or {lean}`Fault.may`
keeps its fault, so it is not refused here. This is the one test of the readers that the meaning
does not cover. -/
def Query.refusesDistinct (context : EvalContext) (query : Query) (rows : List (List Value))
    (run : QueryRun) : Bool :=
  run.fault == .none && !query.distinctSettled context rows

/-- The run of a query ({name}`Query.run`) for a reader that the meaning does not cover: the same
rows, overflow and mismatch, and the fault {lean}`Fault.may` where the reader refuses the
DISTINCT ({name}`Query.refusesDistinct`). A fault {lean}`Fault.must` or {lean}`Fault.may` of the
run stays. -/
def Query.settledRun (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) : QueryRun :=
  let run := query.run context rows certificate
  if query.refusesDistinct context rows run then { run with fault := .may } else run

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
