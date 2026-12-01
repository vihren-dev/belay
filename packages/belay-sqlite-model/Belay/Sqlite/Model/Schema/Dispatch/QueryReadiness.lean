import Belay.Sqlite.Model.Schema.Dispatch.Execution
import Belay.Sqlite.Model.Queries.Evaluation.QueryRun
import Belay.Sqlite.Model.Queries.Evaluation.SumOrderTest
import Belay.Sqlite.Model.Shared.Execution.Execution
import Belay.Sqlite.Model.Queries.Evaluation.StatementClock
import Belay.Sqlite.Model.Queries.Steps.SourceBags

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
