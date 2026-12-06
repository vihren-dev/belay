import Belay.Sqlite.Model.Schema.Dispatch.Execution
import Belay.Sqlite.Model.Queries.Evaluation.QueryRun
import Belay.Sqlite.Model.Queries.Evaluation.SumCertain
import Belay.Sqlite.Model.Shared.Execution.Execution
import Belay.Sqlite.Model.Queries.Evaluation.StatementClock
import Belay.Sqlite.Model.Queries.Steps.SourceKind

set_option doc.verso true

/-! The readiness check of a query (ADR 0035, D6): before the model gives an output for a query,
the check says whether no valid certificate fails, each valid certificate fails with one error,
or the model does not decide the query. The check reads the faults of the source rows and of the
default run, the mismatch, and the exact overflow test of each {lit}`SUM` call. -/

namespace Belay.Sqlite.Model.Resolved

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

/-- The overflow case of an aggregate call over the rows of one group, over each arrangement of
the rows: the exact test ({name}`sumOrderTest`) of the operand values for {lit}`SUM`, and
{name}`RangeExit.never` for each other call, which never fails ({name}`Aggregate.fails`). -/
def Aggregate.overflowExit (context : EvalContext) (group : List (List Value)) :
    Aggregate → Option RangeExit
  | .sum operand => sumOrderTest (group.map (operand.eval context))
  | .countRows | .count _ | .min .. | .max .. | .avg _ | .jsonGroupArray .. | .jsonGroupObject ..
  | .groupConcat .. | .total _ => some .never

/-- The overflow cases ({name}`Aggregate.overflowExit`) of the calls that {name}`Query.fails`
reads over one group: the calls of {name}`Query.aggregates` and of the aggregate result
columns. -/
def Query.overflowExits (context : EvalContext) (query : Query) (group : List (List Value)) :
    List (Option RangeExit) :=
  query.aggregates.map (·.overflowExit context group) ++
    query.columns.filterMap fun
      | .aggregate call => some (call.overflowExit context group)
      | .scalar _ => none

/-- Whether an aggregate call is a {lit}`SUM` call. For example,
{lean}`(Aggregate.sum (.column 0)).isSum` is true and {lean}`Aggregate.countRows.isSum` is false. -/
def Aggregate.isSum : Aggregate → Bool
  | .sum _ => true
  | .countRows | .count _ | .min .. | .max .. | .avg _ | .jsonGroupArray .. | .jsonGroupObject ..
  | .groupConcat .. | .total _ => false

/-- Whether no call that {name}`Query.overflowExits` reads is a {lit}`SUM` call: no call of
{name}`Query.aggregates` and no aggregate result column is a {lit}`SUM` call
({name}`Aggregate.isSum`). A query that is not an aggregate query can still have such a call in its
fields; the test reads the fields only. -/
def Query.sumFree (query : Query) : Bool :=
  query.aggregates.all (!·.isSum) &&
    query.columns.all fun
      | .aggregate call => !call.isSum
      | .scalar _ => true

/-- The overflow of a query that is not compound over its source rows ({name}`Query.fails`), for
each valid arrangement of the calls:
- {lean}`some false` for a query that is not an aggregate query, or that has {lit}`LIMIT 0`;
- else {lean}`some true` when some call over some group overflows in each arrangement
  ({name}`RangeExit.always`);
- else {lean}`some false` when each call over each group overflows in no arrangement;
- else {lean}`(none : Option Bool)`: the overflow depends on the arrangement, or the test does
  not decide it. -/
def Query.overflowOutcome (context : EvalContext) (query : Query) (rows : List (List Value)) :
    Option Bool :=
  if query.aggregate && query.limit != some 0 then
    let exits := (queryGroups context query (filtered context query rows)).flatMap
      (query.overflowExits context)
    if exits.contains (some RangeExit.always) then some true
    else if exits.all (· == some RangeExit.never) then some false else none
  else some false

/-- The overflow of the run of a query over its source rows ({name}`Query.run`), for each valid
certificate: the overflow of the default run for a compound query, whose overflow reads no
certificate; {lean}`some false` when the window does not bind; else
{name}`Query.overflowOutcome` of the bound query ({name}`Query.bindWindow`). -/
def Query.overflowOn (context : EvalContext) (query : Query) (rows : List (List Value)) :
    Option Bool :=
  match query.compound with
  | some _ => some (query.run context rows).overflow
  | none => match query.bindWindow context.parameters with
    | none => some false
    | some bound => bound.overflowOutcome context rows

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

/-- Whether the meaning of one query block covers a query statement at this revision (ADR 0035,
D11, slice 2): the statement has no subqueries, its query is not compound, and no source of the
query is a derived source. -/
def Query.coveredWith (query : Query) (subqueries : List Query) : Bool :=
  subqueries.isEmpty && query.compound.isNone && query.sources.all (!·.source.isSubquery)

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

/-- Whether the model describes a query statement on a database, with the counters that it reads:
{name}`Query.readyWith` in the context of the statement ({name}`statementContext`) with the run of
the query ({lit}`Query.runOn`). It is the support check of the query statements of
{lit}`runStatement`. Use {lean}`(none : Option Database)` for the initial database outside a
two-state observation. -/
def Query.described (query : Query) (clock : Int) (counters : Counters) (parameters : List Value)
    (database : Database) (subqueries : List Query) (initial : Option Database := none) : Bool :=
  query.readyWith subqueries (statementContext clock counters parameters database subqueries
    initial)
    (query.runOn clock counters parameters database subqueries initial)

end Belay.Sqlite.Model.Resolved
