# belaySurface

The surface: the library that Lean developers import, `Belay`, with the SQLite surface under
`Belay.Sqlite` (ADR 0016). Its Lake package has the name `belaySurface`. Projects require the
package `belay` in the top-level folder of the repository, which requires this package (see
"Install" in the [README](../../README.md)). It imports the model only through the roots of the model's Lake
libraries, such as `Belay.Sqlite.Model`, `Belay.Sqlite.Model.Codec` and
`Belay.Sqlite.Model.Exec` (the terms of statement syntax that
`sql r"..."` gives), and reads SQL text with the text package below it,
`packages/belay-sqlite-text`.

The text package calls the SQLite parser library while a file elaborates, so the modules of
both packages are precompiled and linked with the library. Lake compiles the library's C code
with the text package, so a build needs only the pinned Lean:

```sh
lake build Belay Belay:shared
```

Lake loads the precompiled modules for `lake build`, `lake lean FILE` and the editor's server.
`lake env lean FILE` does not load them, and `lean` then stops at the first parser call.

## Programs and runs

A script is SQL text as data: `sql r"..."` gives a `Script`. A program can use the output of a
statement to choose what it sends next. `Sql α` is the type of programs that give a value of type
`α`, and it is a monad:

```lean
def closeAndCount : Sql (Option Value) := do
  sql r"UPDATE invoices SET status = 'closed' WHERE amount = 0"
  single (sql r"SELECT count(*) FROM invoices WHERE status = 'open'")
```

- `Sql.pure v` sends no statement. `Sql.exec statement values rest` sends one statement and
  gives `rest` one concrete `Reply`. The reply is `.rows xs` in the order received,
  `.done n` with the change count, or `.error code` with the SQLite error code.
- `send s : Sql (List Reply)` sends each statement of `s` and returns the replies in order.
  It continues after an SQL error. Use `replies.allOk` to check that no reply was an error.
- `query s : Sql (Except Nat (List (List Value)))` sends exactly one statement. It returns
  `.ok xs` for rows, `.ok []` for a completion, or `.error code` for an SQL error.
- `queryBag s` ignores row order and keeps duplicate rows and SQL errors.
- `single s : Sql (Option Value)` returns `some v` for exactly one row with one value
  and `none` otherwise. Use `scalar s` to distinguish `.error code` from `.ok none`.
- A script on its own line in a `do` block is sent, and its value is dropped.

`Sql` has a `LawfulMonad` instance. `Sql.runFrom_bind` composes runs on the full connection
left by the first program, including its transaction and counters, and at the next statement
index. `send_append` and `Sql.runFrom_send_append` give this composition for two scripts.

`db.run p` runs a program or a script on a database, and `p.run db` (`Sql.run`) is the same run
of a program. A script runs as the program `send s`. A run samples one permitted path.
For a listed choice it takes the first result. For a predicate it takes the stored sample.
The result is a `Run α` with these fields.

- `value : Option α` holds the program's value. If a statement gives `Output.unmodeled`,
  the program stops and `value` is `none`.
- `outputs : List Output` retains the model's descriptors for each statement that ran.
  For example, a query can have a descriptor with several permitted results. Its reply
  contains one list of rows.
- `db` and `start` are the valid databases at the end and at the start.
- `transaction`, `foreignKeys` and `recursiveTriggers` describe the final connection.

The preservation theorem supplies the final database's validity proof. A run preserves the
model's outputs and result fields directly. It does not decide validity at runtime.
`Run.ofValid` takes this proof and the result predicate of the first statement.

The last argument of a run is the environment, `env := e`, with `Env.default` when it is not
given. `Env.default` has no clock: a statement that reads the clock, such as
`CURRENT_TIMESTAMP`, gives `Output.unmodeled`. `clockAt "2026-10-20 12:00:00"` gives that time,
in UTC, to every statement; Lean checks the text where it is written. `Env.atTime` takes the time
in Julian-day milliseconds, and `{ clock := some f }` gives the time `f i` to statement `i`.

```lean
example : (start.run (env := clockAt "2026-10-20 12:00:00") do
    single (sql r"SELECT date('now')")).value = some (some (("2026-10-20" : String) : Value)) := by
  decide +kernel
```

A connection also has three counters: the value of `changes()`, `total_changes()` and
`last_insert_rowid()`. The environment gives them at the start of the run. `Env.default` knows
none of them: a statement that calls a counter function before a write of the run has set that
counter gives `Output.unmodeled`. `Env.newConnection` gives 0 to each counter, as a new SQLite
connection does. A write sets the counters that it changes, so the next statement can read them.
The fields are independent: `{ Env.newConnection with clock := some f }` has both.

```lean
example : (start.run (env := Env.newConnection) do
    single (sql r"SELECT changes()")).value = some (some (0 : Value)) := by
  decide +kernel
```

`Script.run_env` states that a run in which no statement reads the clock and no statement ends at
a counter that the run does not know is the same in every environment.

## SQL in separate files

`sql_file "sql/schema.sql"` reads a file at compile time and gives the same `Script` as `sql r"..."`
for the same text. The path is relative to the package that owns the Lean file, so the form works
from any folder and after the package moves. Every parameter of the file, including `$name`,
becomes an argument of the definition, in the order of its first appearance:

```lean
def schema := sql_file "sql/schema.sql"
```

- `sql_file "sql/m.sql" (section := "up")` selects one direction of a migration file. The
  `-- +goose Up` and `-- +goose Down` markers and the dbmate `-- migrate:up` and `-- migrate:down`
  markers are known. A file with direction markers needs a section.
- `sql_file "sql/seed.sql" (against := db)` also checks each statement against the database `db`
  and reports the problems at the form. The value of the form does not change.
- `sql_module Queries from "sql/queries.sql"` defines `Queries.name` for each statement that
  follows a `-- name: name` marker. The ordinary comment lines after the marker become the
  docstring, and the docstring ends with the SQL location. A suffix such as `:one` is ignored.
  `(against := db)` works as for `sql_file`.
- A marker or tool syntax inside a string, a comment or a trigger body is ordinary SQL text and
  names nothing.

An external SQL edit is not seen by a Lean file that is already open: restart the Lean file, or
run `lake build`. If the compiler cannot decide which package owns the Lean file, for example
with two nested Lake projects of one name, write `set_option belay.sql.packageRoot ".." in`
before the form. The value is a path relative to the folder of the Lean file.

### Check that a build is fresh

Lake rebuilds a library after an SQL edit only when the lakefile lists the SQL files as inputs
of the library:

```lean
input_dir sqlFiles where
  path := "sql"
  text := true
  filter := .extension "sql"

lean_lib App where
  needs := #[sqlFiles]
```

`lake exe belay-sql-check` compares the SQL files that the compiled libraries of the current
package read with the files on disk. It builds nothing. It prints, for each library, the number
of modules and SQL sources and the number of stale sources, and for each stale source its package,
path, declarations and the `lake build` command. `--library App` checks one library. The exit code
is 0 when all sources are fresh, 1 when a source changed or is missing, and 2 when a library could
not be read, for example because it is not built. Line-ending changes are not edits. With `--costs`
the tool reports proof costs instead; see "Proof costs".

## Check SQL examples in documentation

With `set_option doc.verso true`, a `sql` code block in a docstring runs its SQL while Lean
elaborates the file. `(db := start)` names the closed database that the block starts from. The
lines that start with `--` at the end of the block state the expected text: the cells of each
row joined by ` | `, and the rows joined by newlines. A block that does not return this text is
an error at the block. A named header argument binds the parameter of the same name, for example
`(v := 5)` for `:v`. `(values := lists)` binds every parameter by number, `(env := environment)`
gives the clock, `(expected := outputs)` states the exact `List Output`, and `+error` expects the
first SQL failure. `Belay.Sqlite.Check.DocGuide` explains each option with checked examples.
A statement with the output `Output.permitted` has results that the model does not list, so its
expected text fails even when it equals the result of the model; `(expected := outputs)` can
state the complete output, with the `Output.permitted`.


## Proof costs

Lean can tell how much work the body of each proof took. The proof-cost collector records that
number for named theorems and for definitions whose value is a proof, and `lake exe
belay-sql-check --costs` reports it. A baseline file and an allowance that you set turn the
report into a CI check that fails when a proof gets more expensive.

### Turn collection on

The collector is a separate module. `import Belay` does not install it. Import it, and set the
option `belay.proofCosts`, which is false by default:

```lean
import Belay.Sqlite.ProofCost

set_option belay.proofCosts true

theorem costly : (List.range 30).length = 30 := by decide
```

To measure every module of a library, set the option in the lakefile. The `weak.` prefix lets
Lean accept the option in modules that do not import the collector:

```lean
lean_lib App where
  leanOptions := #[⟨`weak.belay.proofCosts, true⟩]
```

With the option off, the collector hands each command to Lean's own handler and stores nothing.
A module that does not import it is not affected at all. The collector does not change
`Elab.async`, the output or the declarations of a compile.

### What a count measures

A count is the number of internal heartbeats that Lean spent to elaborate the body of one
declaration, for example the tactic block of a theorem. One budget unit of `maxHeartbeats` is
1000 internal heartbeats, and the report shows budget units with three decimal places, so each
shown number is exact.

- A count does not include the statement, the check of the finished proof by the kernel, or the
  time of the automatic SQL check.
- A proof inside another declaration, a `where` or `let rec` helper, and a declaration that Lean
  generates belong to the record of the declaration that contains them or have none.
- A definition whose type is a proposition is a proof and gets a record. A definition of a
  proposition, such as `def p : Prop := True`, does not.
- An `example` gets a record, named by its source position.
- Private names and examples change with edits, so a baseline does not compare them. The report
  lists them in their own section.
- Counts of one proof differ by a few units between runs, and by async mode (`Elab.async`) and by
  the order of the proofs in the file. A count is a measurement, not a limit.
- The collector adds work to every measured compile. In a sample of three proof commands of this
  package, the work of the commands was about 9 percent higher with collection on (7.26 million internal
  heartbeats, against 6.68 million without). It can push a proof that is close to
  `maxHeartbeats` over that limit; raise the limit for the compile that collects.
- A Lean upgrade changes counts. The record stores the compiler version and the measurement
  scheme, and the tool never compares records of different versions or schemes. After an upgrade,
  create a new baseline.

### Report

Run the tool after a successful `lake build`. It reads the compiled files and builds nothing.

```text
lake exe belay-sql-check --costs [--library NAME]
```

The report lists, for each library, its proofs by module and declaration, then the private and
anonymous ones, then the theorems without a completed count. A theorem is without a count when
its module was compiled without the collector, or when the collector could not give an exact
count. A module whose Lean file changed after it was compiled is an error, because its counts
may not describe the file: the tool tells you to run `lake build` again. When a recompile fails,
Lake deletes the compiled file, so the tool reports a missing file with the same advice and shows
no old counts. The check sees edits of the Lean file only. After a change of an import, of the
lakefile or of a compiler option, run `lake build` before the tool. The option `--costs` runs
alone; the check of SQL files is a separate invocation of the tool.

### Fail CI when a proof gets more expensive

Save the report as the baseline, and keep the file in version control:

```text
lake exe belay-sql-check --costs --json > proof-costs.json
```

Then compare the next build with it. The allowance is the growth in budget units that you
accept for each proof. It has no default, so write the number that fits your project:

```text
lake exe belay-sql-check --costs --baseline proof-costs.json --allowance 2.5
```

A proof has grown when its count is more than the baseline count plus the allowance. The
allowance is a decimal number with at most three decimal places. The tool never writes the
baseline file; to accept the new costs, save a new report. The exit code is:

| Code | Meaning |
| ---: | --- |
| 0 | No proof grew, and every baseline proof has a completed count. Proofs that are new are listed. |
| 1 | A proof grew, a proof of the baseline has no completed count now, or a proof failed. |
| 2 | Records were made by another compiler or scheme, the baseline or a library cannot be read, a module is stale, or the arguments are wrong. |

A proof that you rename or remove is a baseline proof with no completed count, and a new proof
under the new name. Save a new baseline after such a change. Use `--library NAME` the same way
for the baseline and the comparison: a library that the baseline has and the comparison does not
select counts as a library with no proofs, so the run fails.

## Claims about every database

`Holds q db` says that every possible result of the query has a row. `Empty q db` says that
all its possible results have no rows. `Fails q db` says that the query gives an error.
An unmodeled query satisfies none of these claims. For `Output.permitted`, a row claim checks
the sample and each result that the statement meaning permits. An ungrouped aggregate can give
one row for every permitted order while
the value in that row varies. Such a query satisfies `Holds`. Use the query-form lemmas, such as
`Holds.iff_selectOne_count`, to express a claim in terms of the catalog and stored rows.
A free database cannot be evaluated with `decide`; supply its schema facts and use the laws.

The `sql_simp` simp set resolves and evaluates common expressions, including parameters,
comparisons, Boolean operators, `BETWEEN`, `COLLATE`, `count(*)` and `sum`. For example,
`simp [sql_simp]` turns a resolved `count(*)` into the length of its group. The aggregate
equations also have `grind` attributes. For a conditional law, use
`simp (disch := assumption) [sql_simp]` when its hypotheses are already available.

For integer and NULL inputs, `sumOf_fails_iff` describes overflow by the first integer
prefix sum outside the 64-bit range. Later integer cancellation does not clear that overflow.
When every prefix fits, `sumOf_value_of_fits` gives NULL for no integer inputs and the exact
integer sum otherwise. These laws require integer or NULL inputs; text and REAL inputs use
the general aggregate equations and SQLite's conversion rules.

`Run.query_prepareError` covers a query whose statement resolves to a preparation error,
such as a missing table or column: the run returns that error and no result.
`resolveStatement_select_body_prepareError` gives the error of an expression in the body of a
SELECT without repeating the statement interpreter. `Run.send_unready` covers a query that may
fail or has a nested subquery with a fallible call: the run returns neither a result nor an
error. Keep those cases in proofs: a row satisfying a filter does not imply `Holds` if another
row can make evaluation fail.

For a scalar call without `FROM`, `resolveStatement_selectNoFrom_columns` admits a resolved
scalar column, including a fallible function. `Connection.SelectReady.of_phases` and
`Run.send_mustFail` take a quiet statement, so they keep the run's fault and the filter.
Thus `SELECT abs(1)` holds, `SELECT abs(-9223372036854775808)` fails, and adding `WHERE 0`
skips that failing projection and makes the result empty, for every database.

`Succeeds program predicate` states that every database satisfying the Lean predicate runs
the program without an error or an output that ends the run. It checks every complete
environment: one that supplies a clock and knows all three counters, at any values. Use
`program succeeds` for the always-true predicate, `program succeeds on shop` for the databases
with the catalog of the database `shop` (`Database.HasCatalog`), or
`program succeeds where query` for `Holds query` as the predicate. The query must be one
read-only statement. `program succeeds on shop where query` needs both.

Success checks the continuation for each permitted reply. This includes each row order
within a tie, every result listed by `Output.oneOf`, and the sample and all results that
`runScriptPermits` admits for `Output.permitted`. The continuation receives only the rows
of the chosen result. For example, `LIMIT 1` without a fixed order can select a successful
branch in the sample and a failing branch in another execution. A failing branch refutes
the claim. A passing sample leaves untested alternatives undecided.

`Succeeds.allOk` gives the guarantee for the actual public run. `Succeeds.script_iff` says
that scripts without INSERT from a query need only this output check. Their later
statements are fixed and each step has one successor. `Sql.SucceedsFrom` exposes the same branch predicate for a specific clock,
statement index and connection, including incomplete environments.

For a query, `Script.query_allOk_iff` characterizes the default run: `Fails` is false and
its output does not end the run. `Succeeds.of_query` and `Succeeds.of_holds` turn successful
default observations into universal success. The converse is not required: supplying a
clock can make `CURRENT_TIMESTAMP` succeed although its default observation ends the run.

`Succeeds.iff_createIndex` gives the exact conditions for `CREATE INDEX` and `CREATE UNIQUE
INDEX`: the table exists, both names pass the reserved-name checks, no table or index uses
the new name, the terms and filter resolve, and a unique index has no conflicting rows.
`LiteralData.uniqueRows_of_column_groups` connects a no-duplicate GROUP BY claim to the
column key check. This direction is sufficient: repeated NULLs group together but do not
conflict in a unique index. The grouping and index must use the same collation.

## Compare programs

`Sql.EquivAt` compares the sets of complete executions at a starting context.
These include the requests, concrete replies, return value and final connection.
An unsupported execution keeps its attempted request and earlier events.
The wording of the diagnostic and the choice of a sample do not affect equality.

For a rewrite that changes the SQL, use `Sql.ObservationEquivAt` to compare
return values and replies. To check that later code can use the same connection,
compare the two identity views with `Sql.View.EquivAt`. This also checks the
clock and next statement index. A quiet view hides successful replies, while
errors and the program's return value remain visible.

`Sql.pre_iff_branches` relates host branches to the core precondition on
event traces. `Sql.pre_iff_check` specializes it to host postconditions
that inspect the replies and reached state.

## Prove claims about a SELECT

A result of a query is ranked rows (`Bags.Ranked`): the tie groups of the `ORDER BY` terms
in their order, each group a bag of rows whose order SQLite does not promise. Without
`ORDER BY`, all the rows are one group. The model gives each result in a canonical form: it
drops empty groups and writes a group whose rows are all equal as groups of one row, so a
result without rows has no group. Count the rows with `·.toBag.card`, not with the length of
the result. Five observations state what a run returns:

- `run.returnsResult property`: the run has one output, a result, and each result that
  the model permits satisfies `property`, a property of ranked rows.
- `run.returnsBag rows`: the run returns a result, and each result that the model permits
  has the rows `rows` in some order.
- `run.returnsLists property`: the run returns a result, and each list of rows that SQLite
  may give for it satisfies `property`. Use it for a claim about the order of the rows.
- `run.returnsRows property`: the run returns a result, and each of its rows satisfies
  `property`. A result without rows satisfies it.
- `run.returnsError property`: the run has one output, an error whose result code
  satisfies `property`. Use `fun _ => True` for any error.

On a concrete database with listed results, the kernel checks `returnsResult`, `returnsLists`
and `returnsRows` with a decidable property, and `returnsBag`, using `decide` or `decide +kernel`.
For `returnsLists`, it checks each order of each group, so it suits only small groups. At a
permitted output, prove the property for the sample and each result of the statement meaning.
Use `(run.testResult property).outcome` in compiled code. It gives `.holds` or `.fails`
on listed outputs. A permitted sample gives `.fails` if it violates the property, and
`.undecided` otherwise. The error claim `returnsError` has a
computable decision for a decidable property of the error code.

`Holds`, `Empty` and `Fails` are these observations of the default run of a query. An
unmodeled stop, no output and more than one output satisfy no observation. In compiled code,
use `(Holds.test q db).outcome`, `(Empty.test q db).outcome` or `(Fails.test q db).outcome`.

The tactic `sql_select` proves such claims for every database with a given catalog. It
also proves `Sql.check` of a query at a context and claims about the results of a query.
For example, with `schema : db.HasCatalog invoices` as the only hint:

```lean
theorem customer_present (db : Database) (env : Env) (schema : db.HasCatalog invoices) :
    (db.run (query customerOfFirst customerOfFirst_one) env).returnsRows firstCellPresent := by
  sql_select [schema]
```

Here `invoices` is the catalog of a table `invoices`, `customerOfFirst` is a script of one
SELECT of the customer of the invoice with `id` 1, and `firstCellPresent row` says that the first
cell of `row` is not NULL.

The tactic applies an execution rule, which turns the claim into a claim about each result
that the model permits. Then it applies the rules of the SELECT phases to the facts that it
gets: sources, expressions, filter, grouping, aggregates, `HAVING`, projection,
`DISTINCT`, order, window, compounds and subqueries. It closes the last goal with the
`sql_select_simp` simp set and the hints. Hints apply first, in the given order. A hint can
be a fact, a rule, or a definition of the claim that the simplifier must unfold.

When `sql_select` cannot close a goal, the goal stays open with a warning that names the
phase and the reason, for example:

```text
sql_select stopped in the result phase: the facts that the rules give do not prove the goal.
```

Prove the goal that stays open, or pass the rule or the fact that it needs as a hint.

To add a rule, prove it as a theorem and register it under one of the phases `source`,
`expression`, `filter`, `group`, `aggregate`, `having`, `project`, `distinct`, `order`,
`window`, `compound`, `subquery` or `execution`:

```lean
attribute [local sql_select_rule filter] myFilterRule
```

Registered rules apply after the hints, in the order of their qualified names. Use `local`
to limit a rule to the current section or file.

`sql_run` gives the SELECT obligations of a `Sql.check` goal to `sql_select`. `sql_auto`
and `#sql_check` try it in their search, so they also prove claims about the results of a
query.

An execution rule applies only to a statement that lists the results of its query. Its premise
`query.permittedOn clock counters parameters database subqueries initial = none` says this.
`sql_select` proves it for a query without aggregates and without `DISTINCT`. For other queries,
`sql_listed` tries a sufficient check: the certainty tests of the query hold on every list of
source rows. It proves, for example, the premise of `count(*)` over any rows. Pass the
definition of the query as a lemma:

```lean
example : countsQuery.permittedOn clock counters parameters database [] initial = none := by
  sql_listed [countsQuery]
```

With known clock and counter values, a single block can give `Output.permitted` when its
readiness test establishes success and its certainty tests cannot list the results. For
example, `group_concat` can read rows in different orders. A linked SELECT can also give
a permitted output when a derived source, CTE, view or compound term makes a choice.
The output contains the sample. The proof predicate admits each ranked result of the
nested meaning. For example, an unordered inner LIMIT can change which rows an outer
ORDER BY sorts. A scalar subquery can also give a permitted result. On integers 1 and 2,
`SELECT (SELECT group_concat(x) FROM t)` lists '1,2' and '2,1'. A predicate on that scalar
gives empty rows when both values fail it. When enumeration exceeds the work budget,
the output gives the permitted sample in scan order. For
`SELECT (SELECT v FROM (SELECT 9 AS v, 1 AS k UNION ALL SELECT 3, 1) ORDER BY k)`,
the output lists 3 and 9. Each row can come first in the tie.
A scalar on an outer table shares its choice across rows with the same enclosing cells.
The listed results contain one choice per key. A product above the budget gives the sample.
With `LIMIT 1`, a correlated membership subquery can use either row. The listed results
share one window at each repeated enclosing key. An empty window gives false for `IN`.
For a listed output, check the selected rows against the list. For a permitted output,
`runScriptPermits_of_expressionCheck` connects a successful certificate check to the program
step when the certificate's reads succeed.

For a read with `query` in a program, `sql_run` first tries
`sql_select`, then the rows of the step when evaluation gives one result. When neither applies
and evaluation proves the premises of `Sql.check_query_meaning` (for example, the query is
ready), `sql_run` turns the read into a goal about the meaning of the query, for a listed output
and for a permitted output alike.

When a permitted output leaves the test of a premise or of the conclusion undecided at a
candidate database, the search of `#sql_check` continues with the next candidate. A certified
`TestOutcome.fails` of one part refutes a conjunction also when the test of the other part is
undecided; the reason of an undecided test is reported only when the whole claim stays
undecided.

In a grouped query, SQLite's query plan chooses the row of a group that a column outside an
aggregate reads. For a query statement that the meaning covers, the model permits each row of
the group, for each reader independently, also next to `min` or `max`. When the
readiness of the query is `noneFails`, the conditions above decide whether the output lists the
results or is `Output.permitted`, and in both cases `Sql.check_query_meaning` proves a claim
about each result over the meaning. With another readiness, the rule does not apply.

## Check a claim before proving it

`#sql_check P` tries checked proof automation, then searches for a valid database
that refutes `P`. It reports **proved**, **false**, or **unknown**. Unknown gives
no evidence about the claim. The command adds no theorem. For example:

```lean
#sql_check ∀ db : Database, Empty (sql "SELECT 1") db
example : ¬ (∀ db : Database, Empty (sql "SELECT 1") db) := by sql_refute
```

A false SQL claim shows one block, in this order:

- `Database:` and each table of the database, with its column names and one line
  for each row. The cells are SQL literals, for example `'a'`, `1` and `NULL`.
- `Environment:` with the clock and the counters, only when the environment is
  not the checker's default candidate.
- One line for each checked statement with the model's output, for example
  `uniqueEmail: error 19`, with the parameter values of a statement that has some.
- `Construction:` with the SQL that builds the database, once. For a database that
  the search made on a schema text, the construction is the text without its INSERT
  statements, with the rows of each table after the statement that creates it. When the
  text has other statements, such as ALTER TABLE, the construction is the text without
  its INSERT statements, then the rows of every table between
  `.dbconfig enable_trigger off` and `.dbconfig enable_trigger on`, so no trigger fires.
  The shell prints each of these settings when it runs them.
- `SQLite replay:` with one script for the pinned `sqlite3` shell. When the claim
  runs several scripts, the script starts each of them after the first on a new
  database with `.open :memory:`.

The `Database:` and `Environment:` lines need a share of the budget. When that share
is not sufficient, the block omits these lines and still reports the counterexample.

### Claims about programs

The command also checks claims about programs: `Sql.check`, `FreshEnsures`,
`Sql.Equiv`, `Sql.EquivAt`, their observation and view variants, and
`Migration.PreservesAt` and `Migration.CommutesOn`. The proof attempt includes the
search of `sql_auto`. A false claim adds these lines to the report:

- `Failing observation:` tells which run fails the check, or how the runs of two
  programs differ.
- `Initial database of the run:` names the database of a claim that fixes its
  context with a defined name.
- `Note:` says that the program runs Lean code after the scripts that the replay
  sends. The failing result is then the result of the model for the whole program,
  and not the result of one statement in SQLite.

The replay sends the scripts that the programs send first. A difference between samples
refutes an equivalence when at least one side has a certified single branch.
For example, two opposite choices from the same unordered pair can disagree
on the sample while permitting exactly the same values. Without a certificate
the comparison remains open. The explanation, the replay and the shrinking of a witness each use a part
of `sql.checkBudget`. A false claim about an equivalence can need a budget of
about 250000 units to show its explanation and its regression example.

Use `with (schema := db! "CREATE TABLE custom(x);")` to guide inference, or
repeat `(db := candidate)` after `with` for an ordered candidate sequence. Without
`schema :=`, the first `(db := candidate)` is also the schema of the search. The search tries
the schema's own rows, then each table with one more row: a variant of the table's first row
with the first ASCII letter of each text in the other case, the same row again, or NULL in a
column that allows it. For example, the row `'ann@x.io'` gives a second row `'Ann@x.io'`.
`(env := environment)` supplies the environment; `(input name := value)` supplies
a quantified input, even when its binder is named `schema` or `env`. These inputs
work with both frontends. They are proposals: claim preconditions are checked,
not assumed. The explicit tactic `sql_refute (db := candidate)` checks a supplied
witness independently of search bounds.

The inputs do not change the claim. `M preserves Q with (schema := shop)` is still a
claim about all databases, and it can be false on a database of another schema.
When such a check answers unknown and the claim has no `HasCatalog` premise,
`#sql_check` adds a note that tells you how to state the claim for the databases
of `shop`: `M preserves Q on shop`.

| Lean option | Default | Meaning |
| --- | ---: | --- |
| `sql.check` | true | Check SQL theorem statements in the background |
| `sql.checkBudget` | 100000 | Lean heartbeat units (in thousands); zero disables checking |
| `sql.checkRecursionLimit` | 4000 | Finite reduction depth; zero disables checking |
| `sql.checkCandidates` | 10000 | Maximum candidates screened, including explicit witnesses |
| `sql.checkMaxRows` | 2 | Maximum generated rows per table |
| `sql.checkRandomSamples` | 4 | Seeded random databases after the small table contents |
| `sql.checkSeed` | 0 | Reproducible sampler seed |
| `sql.checkSize` | 2 | Plausible size parameter; fixed-bound SQL draws are size-independent |
| `sql.checkShrinkAttempts` | 16 | Shrink steps of a counterexample; zero keeps the first witness |
| `sql.checkTimeLimit` | 10000 | Milliseconds of compiled work (candidates, data) for one check |
| `trace.sql.check.samples` | false | Print the start index of each candidate-generation pass |

Use `set_option sql.checkBudget 500000 in` before a command or tactic for a
larger search. A heartbeat budget is not a wall-clock deadline: the checker
computes candidates and data with compiled code, which counts no heartbeats, and
`sql.checkTimeLimit` bounds that work. A check that reaches the time limit gives
`unknown` with that reason.

The search tries the explicit witnesses first. Then, for each parameter value, it
tries the empty database, then screens candidate databases with compiled code of
the claim: the targeted databases of the inferred schema, the table contents of at most
`sql.checkMaxRows` rows per table, fewest rows first, and the seeded random databases. For
a table content, the search selects one value for every column of a row, from the claim's
constants and boundary values, and each set of selected rows once, in one order. Column
affinity and rowid assignment then apply, so a stored row can have different values, for
example an `INTEGER PRIMARY KEY` column gets the rowid. Selections with different values in
the columns of a row come only from the random databases and from the variants of supplied
rows. The kernel certifies
each candidate that the screen accepts, so the screen cannot make a result wrong.
The checker does not run compiled code that differs from the definition that the
kernel checks: a claim that uses a constant with `implemented_by`, `@[extern]`, an
`unsafe` or a `partial` definition gets no screen. The search then tries only the
explicit witnesses, the empty database and the databases that the claim names, and the result is
`unknown` with that reason; supply a counterexample with `(db := ...)`.

For arbitrary generators, call `Check.check` with `Check.SampleConfig.witnesses`,
or `Check.checkCandidates` with an elaboration-monad callback. `Check.refuteWith`
accepts a custom quantified-input selector. The certificate and replay APIs stay
separate: a programmatic candidate or display record is not itself evidence.
Theorem statements that mention SQL are checked by default, including anonymous
examples and mutual declarations. Only a certified counterexample is an error.
The native editor action appends an independently checked regression example or
proof example. The original false theorem keeps its error until you change it.
Section hypotheses remain premises; the theorem and proof-body assumptions cannot
justify their own check. Set `sql.check false` to keep only explicit checks.
The shared budget includes discovery, all statements in one command, and checking
the offered text. Use a larger budget for a mutual block. Cancellation and resource
exhaustion leave the claim unknown; background diagnostic latency is separate from
ordinary proof elaboration.
An edit to an earlier command cancels a running check. An edit to the checked
command itself discards the result of the old check, which ends within
`sql.checkBudget`.
