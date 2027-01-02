module

public import BelaySqliteDomain.Read
public import BelaySqliteDomain.Resolution.Exec

@[expose] public section

set_option doc.verso true

/-! Statement failures and the ordered prefix delivered before a source failure. -/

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

/-- The errors that the query of an INSERT can end its production with: a datatype mismatch, an
integer overflow, and the error of a function. None of them is a constraint error. -/
inductive SourceFailure where
  /-- A datatype mismatch of a query. -/
  | datatypeMismatch
  /-- An integer overflow of a query. -/
  | integerOverflow
  /-- The error of a function call of a query. -/
  | functionError
  deriving DecidableEq

/-- The error of the statement for a failure of its query. -/
def SourceFailure.toError : SourceFailure → ExecutionError
  | .datatypeMismatch => .datatypeMismatch
  | .integerOverflow => .integerOverflow
  | .functionError => .functionError

/-- The rows that a query produces and the failure that follows them: the rows that the INSERT
receives before the query fails, in order, and the error that ends the production, none for a query
that ends normally. For example, a query that gives two rows and then fails with an integer overflow is
{lean}`({ rows := [[.integer 1], [.integer 2]], failure := some .integerOverflow } : SourceProduction)`. -/
structure SourceProduction where
  /-- The rows before the failure, or all rows. -/
  rows : List (List Value)
  /-- The error that stops the production after {lit}`rows`, or none. -/
  failure : Option SourceFailure
  deriving DecidableEq

end Belay.Sqlite.Model
