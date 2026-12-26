module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! Statement results include rows and the primary result codes for modeled errors. -/

namespace Belay.Sqlite.Model

/-- A row that a statement returns: its cells, with their storage classes and exact payloads. -/
abbrev ResultRow := List Value

/-- What a statement that runs returns. For example, a successful
{lit}`UPDATE t SET a = 1` that changes two rows gives {lean}`({ columns := [], rows := [], changes := some 2 } : StatementOutput)`. -/
structure StatementOutput where
  /-- The names of the result columns, also when no row comes back. -/
  columns : List String
  /-- The rows, in the order that {lit}`statementOutput` describes. -/
  rows : List ResultRow
  /-- The number of rows that a write changed: present for INSERT, UPDATE and DELETE, and
  absent for every other statement. -/
  changes : Option Nat
  deriving Repr, DecidableEq

/-- SQLite's primary result code of a statement error ({lit}`SQLITE_CONSTRAINT` 19,
{lit}`SQLITE_FULL` 13, {lit}`SQLITE_MISMATCH` 20, and {lit}`SQLITE_ERROR` 1 for every other modeled error). For
example, {lean}`ExecutionError.constraintViolation.primaryCode` is 19. -/
def ExecutionError.primaryCode : ExecutionError → Nat
  | .generatedColumn .strictType | .constraintViolation | .constraintFail | .constraintRollback => 19
  | .generatedColumn .stored | .generatedColumn .notNull | .generatedColumn .check => 1
  | .databaseFull => 13
  | .datatypeMismatch => 20
  | .unmodeled | .prepare _ | .transactionAlreadyActive | .noActiveTransaction | .integerOverflow | .functionError
  | .nullColumnDefault | .nonConstantColumnDefault | .checkColumnDefault | .referenceColumnDefault => 1

/-- The error with which a transition stops: the reason of a failure, or the error of a
pending transaction; none for a transition that continues or succeeds. -/
def haltError : SqlTransition → Option ExecutionError
  | .next _ | .halt (.success _) => none
  | .halt (.failure _ reason _) => some reason
  | .halt (.pending _ _ error) => error.map (·.2)

/-- Whether an execution error is a failed write, whose outputs are the {lit}`RETURNING`
names, no rows and no change: a constraint failure or a datatype mismatch, which for a write is
a rowid alias mismatch. -/
def ExecutionError.failsWrite : ExecutionError → Bool
  | .constraintViolation | .constraintFail | .constraintRollback | .databaseFull | .datatypeMismatch => true
  | .unmodeled | .prepare _ | .transactionAlreadyActive | .noActiveTransaction | .integerOverflow
  | .functionError | .nullColumnDefault | .nonConstantColumnDefault | .checkColumnDefault
  | .generatedColumn _ | .referenceColumnDefault => false

/-! Observable statement outputs include result rows, change counts and error codes. -/

/-- The output of one statement. For example, an UPDATE that changes one row gives
{lean}`Output.done 1`, and a query with one row of one integer gives
{lean}`Output.rows [Bags.Bag.ofList [[.integer 1]]]`. -/
inductive Output where
  /-- A statement that returns rows: a query, or a write with {lit}`RETURNING`. The rows are
  ranked ({name}`Bags.Ranked`): tie groups in the order that SQLite promises, each group a bag of
  rows whose order SQLite does not promise. The model gives them in canonical form
  ({name}`Bags.Ranked.canon`), so two outputs {lit}`rows` that permit the same lists of rows are
  equal. An output {lit}`oneOf` can permit the same lists as an output {lit}`rows`. -/
  | rows (result : Bags.Ranked (List Value))
  /-- A statement that returns no rows, with the number of rows that it changed: 0 for a
  statement that is not INSERT, UPDATE or DELETE. -/
  | done (changes : Nat)
  /-- A statement that failed, with SQLite's primary result code
  ({name}`ExecutionError.primaryCode`). -/
  | error (code : Nat)
  /-- A query with two or more ranked results that SQLite may give, for example a LIMIT that
  cuts a tie group. Each result is in canonical form and the results differ, in a fixed order
  ({lit}`compareRanked`). -/
  | oneOf (results : List (Bags.Ranked (List Value)))
  /-- A statement that the model does not describe, with the reason. A run stops at it. -/
  | unmodeled (reason : String)
  /-- A query whose results the model does not list: the argument is one result that SQLite may
  give, the result of the model's own run in canonical form ({name}`Bags.Ranked.canon`). The
  output does not say whether SQLite may give other results: the meaning of the query gives all
  of them, and a conservative test can leave a query with one result unlisted. So this output
  does not say that SQLite gives this result. A claim that must hold for each result is proved
  over the meaning, not over this output. -/
  | permitted (result : Bags.Ranked (List Value))

/-- Whether two outputs are equal: the same constructor with equal arguments. Ranked results
are equal when their groups are equal bags, which the kernel decides through the samples of the
bags ({name}`Resolved.rowBagDecEq`). -/
def Output.beq : Output → Output → Bool
  | .rows first, .rows second => decide (first = second)
  | .done first, .done second => first == second
  | .error first, .error second => first == second
  | .oneOf first, .oneOf second => decide (first = second)
  | .unmodeled first, .unmodeled second => first == second
  | .permitted first, .permitted second => decide (first = second)
  | .rows _, .done _ | .rows _, .error _ | .rows _, .oneOf _ | .rows _, .unmodeled _
  | .rows _, .permitted _
  | .done _, .rows _ | .done _, .error _ | .done _, .oneOf _ | .done _, .unmodeled _
  | .done _, .permitted _
  | .error _, .rows _ | .error _, .done _ | .error _, .oneOf _ | .error _, .unmodeled _
  | .error _, .permitted _
  | .oneOf _, .rows _ | .oneOf _, .done _ | .oneOf _, .error _ | .oneOf _, .unmodeled _
  | .oneOf _, .permitted _
  | .unmodeled _, .rows _ | .unmodeled _, .done _ | .unmodeled _, .error _
  | .unmodeled _, .oneOf _ | .unmodeled _, .permitted _
  | .permitted _, .rows _ | .permitted _, .done _ | .permitted _, .error _
  | .permitted _, .oneOf _ | .permitted _, .unmodeled _ => false

/-- For every two outputs, {name}`Output.beq` is true exactly when they are equal. Proof sketch:
by the cases of the two outputs. -/
theorem Output.beq_iff (first second : Output) : first.beq second = true ↔ first = second := by
  cases first <;> cases second <;> simp [Output.beq]

/-- The equality of outputs, decided by {name}`Output.beq`. A derived instance would move the
proof that two arguments are equal into its result, and the kernel cannot reduce that step for two
equal bags with different lists of rows, so {lit}`decide` could not prove that two such outputs are
equal. -/
instance : DecidableEq Output := fun first second =>
  decidable_of_iff (first.beq second = true) (Output.beq_iff first second)

/-- Whether the output ends a run: only {name}`Output.unmodeled` does. -/
def Output.endsRun : Output → Bool
  | .unmodeled _ => true
  | .rows _ | .done _ | .error _ | .oneOf _ | .permitted _ => false

/-- Whether the output is a statement's error: only {name}`Output.error` is. -/
def Output.isError : Output → Bool
  | .error _ => true
  | .rows _ | .done _ | .oneOf _ | .unmodeled _ | .permitted _ => false

/-- Whether the output is one permitted result of a query whose results the model does not
list: only {name}`Output.permitted` is. -/
def Output.isPermitted : Output → Bool
  | .permitted _ => true
  | .rows _ | .done _ | .error _ | .oneOf _ | .unmodeled _ => false

/-- The reason of a statement whose run the model does not describe on the database: its
support check fails, or it writes to a position without a table. -/
def unmodeledHere : String :=
  "the model does not describe what SQLite does for this statement on this database"

/-- The output of rows whose order SQLite does not promise, such as the rows of
{lit}`RETURNING` or of a query without {lit}`ORDER BY`: one bag of the rows, in canonical form.
For example, {lean}`Output.bag [[.integer 2], [.integer 1]]` equals
{lean}`Output.bag [[.integer 1], [.integer 2]]`. -/
def Output.bag (rows : List (List Value)) : Output :=
  .rows (Bags.Ranked.canon [Bags.Bag.ofList rows])

/-- The output of rows in tie groups, each group a list of rows whose order SQLite does not
promise, in canonical form. For example, {lit}`ORDER BY` a column with the values 1, 1 and 2
gives {lit}`Output.ranked [[row1, row2], [row3]]`. -/
def Output.ranked (groups : List (List (List Value))) : Output :=
  .rows (Bags.Ranked.canon (groups.map Bags.Bag.ofList))

/-- The ranked result of rows in an order that SQLite promises, such as the rows of an
{lit}`ORDER BY` whose terms separate each two rows: each row is a group of one row. It is in
canonical form ({name}`Bags.Ranked.canon`). For example, {lean}`orderedResult [[.integer 1]]` is the
result of {lit}`SELECT 1`. -/
def orderedResult (rows : List (List Value)) : Bags.Ranked (List Value) :=
  rows.map fun row => Bags.Bag.ofList [row]

/-- The output of rows in an order that SQLite promises ({name}`orderedResult`). For example,
{lean}`Output.ordered [[.integer 1], [.integer 2]]`. -/
def Output.ordered (rows : List (List Value)) : Output :=
  .rows (orderedResult rows)

/-- The order of two lists of rows: row by row by {name}`Resolved.compareRows`, a list with
fewer rows first when its rows begin the other. -/
def compareResults : List (List Value) → List (List Value) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | first :: rest, other :: others => (Resolved.compareRows first other).then (compareResults rest others)

/-- The order of two ranked results: group by group, each group by its sample
({name}`Bags.Bag.sample` by {name}`Resolved.rowOrder`) with {name}`compareResults`, a result
with fewer groups first when its groups begin the other. -/
def compareRanked : Bags.Ranked (List Value) → Bags.Ranked (List Value) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | group :: rest, other :: others =>
    (compareResults (group.sample Resolved.rowOrder) (other.sample Resolved.rowOrder)).then
      (compareRanked rest others)

/-- The results that SQLite may give for a query, as the output lists them: each result in
canonical form ({name}`Bags.Ranked.canon`), once, sorted by {name}`compareRanked`. So the output
does not depend on the order in which the model finds the results. -/
def Output.listedResults (results : List (Bags.Ranked (List Value))) : List (Bags.Ranked (List Value)) :=
  Bags.stableSort (fun a b => (compareRanked a b).isLE) (results.map Bags.Ranked.canon).eraseDups

/-- The output of a query from the results that SQLite may give for it
({name}`Output.listedResults`): one result as {name}`Output.rows`, more than one as
{name}`Output.oneOf`, and {name}`Output.unmodeled` for none. -/
def Output.ofResults (results : List (Bags.Ranked (List Value))) : Output :=
  match Output.listedResults results with
  | [result] => .rows result
  | [] => .unmodeled "the model gives no result for this query"
  | first :: second :: rest => .oneOf (first :: second :: rest)

/-- The rows of a ranked result in one order that it permits: the groups in order, each group
as its sample by {name}`Resolved.rowOrder`. SQLite does not promise this order inside a group:
the model uses it to show a result and to give one result to a program. -/
def sampleRows (result : Bags.Ranked (List Value)) : List (List Value) :=
  result.flatMap (·.sample Resolved.rowOrder)

/-- Whether a write statement returns rows: a write with {lit}`RETURNING` expressions. -/
def Resolved.Statement.returnsRows : Resolved.Statement → Bool
  | .insert _ _ returning .. | .upsert _ _ _ returning .. | .insertSelect _ _ _ _ returning .. | .update _ _ _ returning .. | .delete _ _ returning .. =>
    !returning.isEmpty
  | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. | .begin | .commit
  | .rollback | .prepareError _ | .query .. | .setting .. => false

/-! This module describes the output names used by ADD COLUMN's empty-table check. -/

/-- The first check compiled for a generated column also names the result on a
schema error. SQLite tests for existing rows before running pragma_quick_check. -/
def generatedCheckNames (stored quickCheck : Bool) : List String :=
  if stored then ["raise(ABORT,'cannot add a STORED column')"]
  else if quickCheck then
    ["CASE WHEN quick_check GLOB 'CHECK*' THEN raise(ABORT,'CHECK constraint failed') " ++
      "WHEN quick_check GLOB 'non-* value in*' THEN raise(ABORT,'type mismatch on DEFAULT') " ++
      "ELSE raise(ABORT,'NOT NULL constraint failed') END"]
  else []

/-- Output names of ADD COLUMN's empty-table check. SQLite's
{lit}`sqlite3AlterFinishAddColumn` calls {lit}`sqlite3ErrorIfNotEmpty` first for a statement that
resolution marked {lit}`refusesPopulated` (checked natively: its name is the one reported, also
for an empty table, before any later check's name), then for a column with a
nonconstant default ({name}`CatalogColumn.nonConstantDefault`), and for a NOT NULL column without a
non-NULL default. That helper compiles a SELECT of a RAISE expression (pinned SQLite
{lit}`alter.c`), whose name is exposed even when the table is empty. Otherwise a column with
a CHECK constraint, and a column of a {lit}`STRICT` table ({name}`CatalogColumn.strictType`),
has the column of SQLite's SELECT over {lit}`pragma_quick_check`, which checks the existing
rows (ADR 0014, slices 4 and 6; checked natively). Other modeled additions
have no output columns. -/
def addColumnOutputNames (column : CatalogColumn) (refusesPopulated : Bool) : List String :=
  if refusesPopulated then ["raise(ABORT,'Cannot add a REFERENCES column with non-NULL default value')"]
  else if column.generated.any (·.stored) then generatedCheckNames true false
  else if column.nonConstantDefault then ["raise(ABORT,'Cannot add a column with non-constant default')"]
  else if column.generated.isNone && column.notNull && (readDefaultValue column).toOption == some .null then
    ["raise(ABORT,'Cannot add a NOT NULL column with default value NULL')"]
  else generatedCheckNames false (!column.checks.isEmpty || column.strictType.isSome || (column.generated.isSome && column.notNull))


end Belay.Sqlite.Model
