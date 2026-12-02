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

end Belay.Sqlite.Model.Resolved
