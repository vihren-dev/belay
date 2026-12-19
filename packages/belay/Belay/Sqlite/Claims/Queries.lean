import Belay.Sqlite.Claims.RunResults
import Belay.Sqlite.Claims.QueryShape

set_option doc.verso true

namespace Belay.Sqlite

open Belay.Sqlite.Model Lean Elab Tactic

/-- The value of {lit}`query` for the output of its statement:

* {name}`Output.rows`: the rows of the ranked result in one order that it permits: the groups in
  order, each group as its sample ({name}`sampleRows`);
* {name}`Output.done`: no rows;
* {name}`Output.error`: the error code;
* {name}`Output.oneOf`: the rows of the first result in the order of {name}`compareRanked`, as for
  {name}`Output.rows`, so that the run of a program is one run that SQLite permits; no rows for a
  list without results;
* {name}`Output.permitted`: the rows of its one result, in the order of {name}`sampleRows`; the
  output does not say whether SQLite may give other results;
* {name}`Output.unmodeled`: no rows. A run does not give this output to a program; it ends the
  program.

So a program can depend on an order of the rows that SQLite does not promise. A claim that holds
for each order reads the lists that a result permits ({name}`Bags.Ranked.arrange`). -/
def queryResult : Output → Except Nat (List (List Value))
  | .rows result => .ok (sampleRows result)
  | .done _ => .ok []
  | .error code => .error code
  | .oneOf results => .ok (sampleRows (results.headD []))
  | .unmodeled _ => .ok []
  | .permitted result => .ok (sampleRows result)

/-- The only value of a query result: {lit}`some v` for exactly one row of one column {lit}`v`,
and {lean}`(none : Option Value)` for no row, for more rows or columns, and for an error. -/
def singleValue : Except Nat (List (List Value)) → Option Value
  | .ok [[value]] => some value
  | .ok _ | .error _ => none

/-- The tactic that proves the argument {lit}`one` of {lit}`query` and {lit}`single`, or gives an
error that says what the argument must be. It tries {lit}`decide`, then {lit}`rfl`, because a
script with a value {lit}`$x` or with an argument holds a free variable, which {lit}`decide`
refuses. -/
elab "check_one_statement" : tactic => do
  try evalTactic (← `(tactic| first | decide | exact rfl))
  catch _ => throwError "query and single take a script of exactly one statement; send the other statements with send, or write each one in its own query"

/-- {lit}`query s`: the program that sends the statement of script {lit}`s`, a script of exactly
one statement; its value is the rows of the statement ({name}`queryResult`):
{lean}`(.ok [] : Except Nat (List (List Value)))` for a statement without rows, or
{lit}`.error code`. For example, {lit}`query (sql r"SELECT 1")` gives {lit}`.ok [[1]]`. -/
def query (script : Script) (one : script.statements.length = 1 := by check_one_statement) :
    Sql (Except Nat (List (List Value))) :=
  let (statement, values) := script.statements[0]'(by rw [one]; exact Nat.one_pos)
  .exec statement values fun output => .pure (queryResult output)

/-- {lit}`single s`: the program that sends the statement of script {lit}`s`, a script of
exactly one statement; its value is {lit}`some v` when the statement gives exactly one row of
one column {lit}`v`, and none for no row, for more rows or columns, and for an error
({name}`singleValue` of {name}`query`). Use {name}`query` to tell these cases apart. -/
def single (script : Script) (one : script.statements.length = 1 := by check_one_statement) : Sql (Option Value) :=
  (query script one).map singleValue

/-- Whether no output is an error ({name}`Output.isError`) or ends a run
({name}`Output.endsRun`). For example, {lit}`outputs.allOk` after {lit}`let outputs ← send s` tells
whether every statement of {lit}`s` succeeded. Dot notation finds it under {lit}`open Belay.Sqlite`. -/
def List.allOk (outputs : List Output) : Bool :=
  outputs.all fun output => !output.isError && !output.endsRun

/-! Queries as propositions over one database (ADR 0017, S2): {lit}`Holds q db`, {lit}`Empty q db`
and {lit}`Fails q db` state what the query {lit}`q` gives on {lit}`db`, for every result that
SQLite may give for it. On listed outputs, the kernel can decide these claims with {lit}`decide`
or {lit}`decide +kernel`. Compiled code cannot call the result-claim decision instances because
they use classical decision at {name}`Belay.Sqlite.Model.Output.permitted`. The argument
{lit}`query` checks that the script has one read-only statement, also when it has parameters. -/

/-- The output of the first statement of the script on the database, with foreign keys off, as
on a new connection: {lean}`(none : Option Output)` for a script without statements. -/
def Script.outputOn (script : Script) (db : Database) : Option Output :=
  (db.raw.run script).outputs.head?

/-- Whether the script is exactly one {lit}`SELECT` statement: the only kind of statement that a
two-state observation reads ({name}`Model.Syntax.Statement.asQuery?`). A read of a {lit}`PRAGMA` is a
query ({name}`Script.isQuery`) but not a {lit}`SELECT`. -/
def Script.isSelect (script : Script) : Bool :=
  match script.statements with
  | [(statement, _)] => statement.asQuery?.isSome
  | [] | _ :: _ :: _ => false

/-- The shared part of the query tactics: it tries {lit}`decide`, then {lit}`rfl`, because a script with a
value {lit}`$x` or with an argument holds a free variable, which {lit}`decide` refuses, and
{name}`Script.isQuery` reads only the statements, so {lit}`rfl` proves it. The proof {lit}`id rfl` has the
type of the goal, so that the instances of {lit}`Decidable` below match a proposition that holds it. The
error says what a query is. -/
elab "check_query_shape" : tactic => do
  try evalTactic (← `(tactic| first | decide | exact id rfl))
  catch _ => throwError "the script must be one read-only statement: a SELECT, or PRAGMA foreign_keys without a value; remove the other statements, or use Database.run"

/-- The tactic that proves the argument {lit}`query` of the two-state assertions, such as
{lit}`holdsSince`. It proves what {lit}`check_query_shape` proves, and then refuses a script that is not
a {lit}`SELECT`, because the two-state observation reads no other statement. A schema name in a source is
allowed. -/
elab "check_two_state_query" : tactic => do
  let type ← (← getMainGoal).getType
  evalTactic (← `(tactic| check_query_shape))
  if (queryScript? type).isSome && !(← queryTestHolds ``Script.isSelect type) then
    throwError "a two-state assertion reads one SELECT statement; a PRAGMA is not observed over two databases, so use a one-state assertion"

/-- The tactic that proves the argument {lit}`query` of {lit}`Holds`, {lit}`Empty` and
{lit}`Fails`, and of the one-state assertions {lit}`holds` and {lit}`holdsInContext`. It proves what
{lit}`check_query_shape` proves, and then refuses a query whose source names a schema, as
{lit}`before.t` does: a one-state assertion has no initial database to read it from, and the model
would give no rows. The error names the assertions that take the initial database. -/
elab "check_query" : tactic => do
  let type ← (← getMainGoal).getType
  evalTactic (← `(tactic| check_query_shape))
  if ← queryTestHolds ``Script.namesSchema type then
    throwError "the query has a source that names a schema, such as before.t: a one-state assertion has no initial database to read it from; use holdsSince or holdsInContextSince with the initial database, or the ensuresFrom claim, or remove the schema name"

/-- {lit}`Holds q db`: query {lit}`q` runs on {lit}`db` without error and gives at least one row,
for every result that SQLite may give for it. In terms of the formula: the run of {lit}`q` on
{lit}`db` in the default environment returns a result whose bag of rows ({name}`Bags.Ranked.toBag`)
is not empty ({name}`Run.returnsResult`): the run does not stop, and its one output is
{name}`Output.rows` with at least one row, or a nonempty {name}`Output.oneOf` in which each result
has at least one row, or {name}`Output.permitted` with a row in the sample and in each result of
its meaning. It does not hold when the
output is {name}`Output.unmodeled`, for example for a query that reads the clock. For example, on a
table {lit}`invoices` with a row of amount 0, {lit}`Holds (sql r"SELECT 1 FROM invoices WHERE amount = 0") db`. -/
abbrev Holds (q : Script) (db : Database) (_query : q.isQuery = true := by check_query) : Prop :=
  (db.run q).returnsResult (·.toBag.card ≠ 0)

/-- {lit}`Empty q db`: query {lit}`q` runs on {lit}`db` without error and gives no row, for every
result that SQLite may give for it. In terms of the formula: the run of {lit}`q` on {lit}`db` in the
default environment returns a result whose bag of rows ({name}`Bags.Ranked.toBag`) is empty
({name}`Run.returnsResult`): the run does not stop, and its one output is {name}`Output.rows`
without rows, or a nonempty {name}`Output.oneOf` in which each
result has no row, or {name}`Output.permitted` with an empty sample and only empty admitted results.
It does not hold when the output is {name}`Output.unmodeled`. -/
abbrev Empty (q : Script) (db : Database) (_query : q.isQuery = true := by check_query) : Prop :=
  (db.run q).returnsResult (·.toBag.card = 0)

/-- {lit}`Fails q db`: query {lit}`q` fails on {lit}`db`: the run of {lit}`q` on {lit}`db` in the
default environment does not stop, and its one output is {name}`Output.error`, with any result code
({name}`Run.returnsError`). It does not hold when the output is {name}`Output.unmodeled`. -/
abbrev Fails (q : Script) (db : Database) (_query : q.isQuery = true := by check_query) : Prop :=
  (db.run q).returnsError fun _ => True

noncomputable instance (q : Script) (db : Database) (query : q.isQuery = true) :
    Decidable (Holds q db query) :=
  inferInstanceAs (Decidable ((db.run q).returnsResult (·.toBag.card ≠ 0)))

noncomputable instance (q : Script) (db : Database) (query : q.isQuery = true) :
    Decidable (Empty q db query) :=
  inferInstanceAs (Decidable ((db.run q).returnsResult (·.toBag.card = 0)))

instance (q : Script) (db : Database) (query : q.isQuery = true) : Decidable (Fails q db query) :=
  inferInstanceAs (Decidable ((db.run q).returnsError fun _ => True))

end Belay.Sqlite
