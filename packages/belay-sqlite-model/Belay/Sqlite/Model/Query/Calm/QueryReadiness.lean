module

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

/-- The runtime failures specific to adding a generated column. -/
inductive GeneratedFailure where
  /-- A STORED column would need to rewrite existing rows. -/
  | stored
  /-- The computed value of a required column is NULL. -/
  | notNull
  /-- The computed storage class is invalid in a STRICT table. -/
  | strictType
  /-- A CHECK of the added column fails. -/
  | check
  deriving Repr, DecidableEq

/-- A modeled statement error. For example, {lean}`ExecutionError.noActiveTransaction`
reports COMMIT or ROLLBACK without an open transaction. -/
inductive ExecutionError where
  /-- The execution semantics does not model this statement against this database:
  a definition outside the modeled subset, or a write to a position without a
  table. {lit}`resolve` gives no such statement for a conforming database. -/
  | unmodeled
  /-- SQLite refused to prepare the statement; resolution decided the error. -/
  | prepare (error : PrepareError)
  /-- BEGIN encounters an open transaction. -/
  | transactionAlreadyActive
  /-- COMMIT or ROLLBACK encounters no open transaction. -/
  | noActiveTransaction
  /-- A literal write violates a NOT NULL or unique-key constraint, with ABORT: the
  statement's changes are undone. -/
  | constraintViolation
  /-- A row of INSERT violates a NOT NULL or unique-key constraint with FAIL: the
  statement stops and keeps the changes of its earlier rows. -/
  | constraintFail
  /-- A row of INSERT violates a NOT NULL or unique-key constraint with ROLLBACK: the
  statement fails and the open transaction is rolled back. -/
  | constraintRollback
  /-- An automatic rowid would exceed the largest signed 64-bit integer.
  SQLite reports {lit}`SQLITE_FULL` and rolls back an open write transaction. -/
  | databaseFull
  /-- A query's {lit}`SUM` overflows the 64-bit integers: SQLite's {lit}`integer overflow`,
  reported while the statement runs. -/
  | integerOverflow
  /-- A value for a rowid alias that is not an integer after INTEGER affinity, a NULL
  assigned to it by UPDATE, or a value bound to {lit}`LIMIT ?` or {lit}`OFFSET ?` of a query that
  is not an integer ({lit}`Query.bindWindow`): SQLite's {lit}`datatype mismatch`
  ({lit}`SQLITE_MISMATCH`), reported while the statement runs. -/
  | datatypeMismatch
  /-- A JSON function of a query fails: SQLite's {lit}`malformed JSON` or
  {lit}`bad JSON path`, reported while the statement runs. -/
  | functionError
  /-- ADD COLUMN would give existing rows NULL in a NOT NULL column: primary code 1, while the
  statement runs; an empty table permits the addition. -/
  | nullColumnDefault
  /-- ADD COLUMN with a nonconstant default ({lit}`CatalogColumn.nonConstantDefault`) on a table with
  rows: SQLite's {lit}`Cannot add a column with non-constant default`, reported while the
  statement runs with primary code 1; an empty table permits the addition. -/
  | nonConstantColumnDefault
  /-- ADD COLUMN whose CHECK constraint an existing row with the new column's default fails:
  SQLite's {lit}`CHECK constraint failed`, with primary code 1 while the statement runs, not as a
  constraint error; an empty table permits the addition (ADR 0014, slice 4). -/
  | checkColumnDefault
  /-- A generated ADD COLUMN failed before publishing the schema. -/
  | generatedColumn (failure : GeneratedFailure)
  /-- ADD COLUMN of a {lit}`REFERENCES` column with a default other than a literal NULL, foreign
  keys on, on a table with rows: SQLite's {lit}`Cannot add a REFERENCES column with non-NULL
  default value`, with primary code 1, even when a parent row matches. An empty table permits it. -/
  | referenceColumnDefault
  deriving Repr, DecidableEq

/-- The {lit}`RETURNING` expressions of a write. -/
def returningExpressions (returning : List (Resolved.Expr × String)) : List Resolved.Expr :=
  returning.map (·.1)

/-- Whether an INSERT with {lit}`ON CONFLICT` clauses is ready: no clause and no
{lit}`RETURNING` expression has a fallible call. -/
def upsertJsonReady (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String)) :
    Bool :=
  !(clauses.flatMap Resolved.ConflictClause.expressions ++ returningExpressions returning).any
    (·.any Resolved.Expr.isFallibleCall)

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
