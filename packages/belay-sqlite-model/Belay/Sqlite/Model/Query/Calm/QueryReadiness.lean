module

public import BelaySqliteDomain.Write.Types

public import BelaySqliteDomain.Read.Bounds

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import BelaySqliteDomain.Resolution.Exec -- shake: keep
public import BelaySqliteDomain.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Eval.NestedQuery
import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! Query readiness reports statement errors before the executor constructs an outcome. -/

namespace Belay.Sqlite.Model

/-! The readiness check of a query (ADR 0035, D6): before the model gives an output for a query,
the check says whether no valid certificate fails, each valid certificate fails with one error,
or the model does not decide the query. The check reads the faults of the source rows and of the
default run, the mismatch, and the exact overflow test of each {lit}`SUM` call. -/

namespace Resolved

/-- The answer of the readiness check of a query ({lit}`Query.readiness`, ADR 0035, D6):
- {lit}`noneFails`: no valid certificate of the query fails;
- {lit}`fails error`: each valid certificate fails, and the error of each run is {lit}`error`;
- {lit}`refused`: the check does not decide the query, and the model does not describe it. -/
inductive Readiness where
  /-- No valid certificate fails. -/
  | noneFails
  /-- Each valid certificate fails with this error. -/
  | fails (error : ExecutionError)
  /-- The check does not decide. -/
  | refused
  deriving Repr, DecidableEq

/-- The error of a run, in the order of the statement effect:
{lean}`ExecutionError.datatypeMismatch` for a mismatch, else {lean}`ExecutionError.integerOverflow`
for an overflow, else {lean}`ExecutionError.functionError` for the fault {lean}`Fault.must`, else
{lean}`(none : Option ExecutionError)`. -/
def QueryRun.error (run : QueryRun) : Option ExecutionError :=
  if run.mismatch then some .datatypeMismatch
  else if run.overflow then some .integerOverflow
  else if run.fault == .must then some .functionError else none

/-- The readiness check of a query over its source rows {lit}`source` with the run {lit}`run`,
which the callers give as the run with the default certificate ({name}`Query.run`):
- {name}`Readiness.refused` when the fault of the source rows is not {lean}`Fault.none`, or the
  fault of the run is {lean}`Fault.may`;
- else {lean}`Readiness.fails .datatypeMismatch` when the run is a mismatch;
- else, by the overflow for each valid certificate ({name}`Query.overflowOn`):
  {lean}`Readiness.fails .integerOverflow` when each overflows;
  {lean}`Readiness.fails .functionError` when none overflows and the fault is {lean}`Fault.must`;
  {name}`Readiness.noneFails` when none overflows and the fault is {lean}`Fault.none`;
  {name}`Readiness.refused` when the overflow depends on the certificate. -/
def Query.readinessWith (context : EvalContext) (query : Query) (source : SourceRows)
    (run : QueryRun) : Readiness :=
  if source.fault != .none || run.fault == .may then .refused
  else if run.mismatch then .fails .datatypeMismatch
  else match query.overflowOn context source.rows with
    | some true => .fails .integerOverflow
    | some false => if run.fault == .must then .fails .functionError else .noneFails
    | none => .refused

/-- The readiness check of a query over its source rows: {name}`Query.readinessWith` with the run
with the default certificate ({name}`Query.run`). -/
def Query.readinessOn (context : EvalContext) (query : Query) (source : SourceRows) : Readiness :=
  query.readinessWith context source (query.run context source.rows)

/-- The readiness check of a query over a database (ADR 0035, D6): {name}`Query.readinessOn` of
the source rows that {name}`Query.source` gives, or {name}`Readiness.refused` when it gives none.
For example, {lit}`SELECT sum(c) FROM t` over the values {lit}`9223372036854775807, 1, -1` is
refused, because only some orders overflow, and over the values {lit}`9223372036854775807, 1` it
fails with {lean}`ExecutionError.integerOverflow`. Use {lean}`(none : Option Database)` for the
initial database outside a two-state observation. -/
def Query.readiness (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database := none) : Readiness :=
  match query.source context database initial with
  | none => .refused
  | some source => query.readinessOn context source

/-- The support check of a query statement with its subqueries, in its context, from the source
rows and the run of the query ({lit}`Query.runOn`):
- its subqueries (those that are no term of a compound) have no fallible call
  ({name}`subqueriesPlain`);
- when the query has source rows, the readiness check ({name}`Query.readinessWith`) does not
  refuse, and the meaning covers the statement ({name}`Query.coveredWith`) or the readers that
  the meaning does not cover do not refuse the DISTINCT of the run ({name}`Query.refusesDistinct`).
  So a statement that the meaning does not cover keeps the refusal of an uncertain DISTINCT
  (ADR 0035, D11). A query without source rows passes, and its output is unmodeled. -/
def Query.readyWith (query : Query) (subqueries : List Query) (context : EvalContext)
    (ran : Option (SourceRows × QueryRun)) : Bool :=
  subqueriesPlain (query.nestedSubqueries subqueries) &&
    ran.all fun (source, run) => query.readinessWith context source run != .refused &&
      (query.coveredWith subqueries || !query.refusesDistinct context source.rows run)

end Resolved

end Belay.Sqlite.Model
