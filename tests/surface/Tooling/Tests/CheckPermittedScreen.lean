import Belay

open Belay.Sqlite Lean Elab

/-! The screen of {lit}`#sql_check` at a query whose step gives a permitted result
({lit}`Output.permitted`). The compiled tests cannot decide a claim about such a run, so the
search does not report a counterexample there: it reports that it cannot decide, on which
database, and what to do next. A run whose outputs list their results is screened in full, also
in a claim whose other runs are undecided. A conjunction is refuted when one part is false and
the other is undecided, a premise that the tests cannot decide is reported with the reason, and
a negation of a claim about a program has a compiled test. After the first database that the
tests cannot decide, the search stops only at a counterexample. The test is
{lit}`tests/surface_check_screen_test.py`. -/

/-- Mark the message of one command, so the test reads each block. -/
elab "labelled_sql " label:str " in " cmd:command : command => do
  logInfo m!"SQL-COMMAND-BEGIN {label.getString}"
  Command.elabCommand cmd
  logInfo m!"SQL-COMMAND-END {label.getString}:"

set_option maxHeartbeats 4000000

/-- The schema of the claims: table {lit}`t` with a key and a text column. -/
def lettersSchema : Database := db! "CREATE TABLE t(k INTEGER, v TEXT);"

/-- {lit}`group_concat` over all rows of {lit}`t`: a permitted result when two rows differ. -/
def concat : Script := sql "SELECT group_concat(v) FROM t"

/-- A true claim: the query gives one row. On a table with two different values, the step gives a
permitted result, which the tests cannot decide. -/
def oneConcatRow : Prop := ∀ db : Database, db.HasCatalog lettersSchema →
  (query concat).check (fun result _ => (match result with
    | .ok rows => rows.length == 1 | .error _ => true) = true) (ExecutionContext.initial db {})

labelled_sql "undecided" in #sql_check oneConcatRow

/-- A false claim: the query gives no row. The empty table lists its result, a row with NULL, so
the search refutes the claim there. -/
def noConcatRow : Prop := ∀ db : Database, db.HasCatalog lettersSchema →
  (query concat).check (fun result _ => (match result with
    | .ok rows => rows.length == 0 | .error _ => true) = true) (ExecutionContext.initial db {})

labelled_sql "listed" in #sql_check noConcatRow

/-- The number of pairs of rows of {lit}`t` whose values in {lit}`v` are not NULL and differ: a
query whose step lists its result. -/
def differentPairs : Script := sql "SELECT count(*) FROM t AS a, t AS b WHERE a.v < b.v"

/-- The check that no two values in column {lit}`v` that are not NULL differ. A query error makes
it false. On a database with {name}`lettersSchema` and two different values in {lit}`v` that
are not NULL, it is false, and {name}`concat` can give a permitted result there. -/
abbrev sameLetters (db : Database) : Prop :=
  (query differentPairs).check (fun result _ => (match result with
    | .ok [[.integer count]] => count == 0 | .ok _ => false | .error _ => false) = true)
    (ExecutionContext.initial db {})

/-- The check of {name}`oneConcatRow` at one database: true, and undecided where two rows differ. -/
abbrev oneConcatRowAt (db : Database) : Prop :=
  (query concat).check (fun result _ => (match result with
    | .ok rows => rows.length == 1 | .error _ => true) = true) (ExecutionContext.initial db {})

/-- A false conjunction: its first part is false where its second part is undecided. The test of
the conjunction fails there ({lit}`Belay.Sqlite.Check.SufficientTest.and`), so the search
refutes the claim. -/
def sameLettersAndOneRow : Prop := ∀ db : Database, db.HasCatalog lettersSchema →
  sameLetters db ∧ oneConcatRowAt db

labelled_sql "conjunction" in #sql_check sameLettersAndOneRow

/-- The same false conjunction with its parts in the other order: the undecided part is first.
The certificate of the counterexample comes from the compiled test
({lit}`Belay.Sqlite.Check.SufficientTest.false_of_outcome`), so the order of the parts does not
change the answer. -/
def oneRowAndSameLetters : Prop := ∀ db : Database, db.HasCatalog lettersSchema →
  oneConcatRowAt db ∧ sameLetters db

labelled_sql "conjunction-reversed" in #sql_check oneRowAndSameLetters

/-- A false claim with a premise that is undecided where its conclusion is false. The search
cannot decide it and gives the reason. -/
def oneRowGivesSameLetters : Prop := ∀ db : Database, db.HasCatalog lettersSchema →
  oneConcatRowAt db → sameLetters db

labelled_sql "undecided-premise" in #sql_check oneRowGivesSameLetters

/-- A false claim with a premise that holds where its conclusion is false, on a table with two
different values. The first part of the premise is undecided there, so the decision of the
premise is not compiled, and its second part holds. The certificate of the premise comes from
its compiled test ({lit}`Belay.Sqlite.Check.SufficientTest.holds_of_outcome`). -/
def oneRowOrDifferentGivesSame : Prop := ∀ db : Database, db.HasCatalog lettersSchema →
  oneConcatRowAt db ∨ ¬ sameLetters db → sameLetters db

labelled_sql "tested-premise" in #sql_check oneRowOrDifferentGivesSame

/-- A false negation of a claim about a program
({lit}`Belay.Sqlite.Check.SufficientTest.not`): the count query always gives one row. -/
def noPairsRow : Prop := ∀ db : Database, db.HasCatalog lettersSchema →
  ¬ (query differentPairs).check (fun result _ => (match result with
    | .ok rows => rows.length == 1 | .error _ => true) = true) (ExecutionContext.initial db {})

labelled_sql "negation" in #sql_check noPairsRow

/-- Two tables: {lit}`s` with a key, then {lit}`t` with a key and a text column. The search fills
{lit}`s` before {lit}`t` and visits the contents with fewer rows first. -/
def twoTablesSchema : Database :=
  db! "CREATE TABLE s(k INTEGER); CREATE TABLE t(k INTEGER, v TEXT);"

/-- The check that table {lit}`s` has fewer than three rows. A query error makes it false. -/
abbrev fewKeys (db : Database) : Prop :=
  (query (sql "SELECT count(*) FROM s")).check (fun result _ => (match result with
    | .ok [[.integer count]] => count < 3 | .ok _ => false | .error _ => false) = true)
    (ExecutionContext.initial db {})

/-- A false claim that the tests cannot decide on many candidates before one refutes it: where
{name}`fewKeys` holds, a candidate with two different values in {lit}`t` is undecided, and only a
candidate with three rows in {lit}`s` is a counterexample. The targeted candidates have at most
two rows in a table.
With a maximum of three rows, the search meets an undecided candidate first. Its second pass
finds a counterexample after many more undecided candidates. -/
def lateCounterexample : Prop := ∀ db : Database, db.HasCatalog twoTablesSchema →
  oneConcatRowAt db ∧ fewKeys db

set_option sql.checkMaxRows 3 in
set_option trace.sql.check.samples true in
labelled_sql "late-counterexample" in #sql_check lateCounterexample

/-- Row presence fails on the empty table. -/
def anyRow : Script := sql "SELECT 1 FROM t"

/-- The postcondition reads the reached database after the query. -/
def postReached : Prop := ∀ db : Database, db.HasCatalog lettersSchema →
  (query anyRow).check (fun _ c => Holds.reached anyRow c) (ExecutionContext.initial db {})

/-- The postcondition reads the actual connection after the query. -/
def postContext : Prop := ∀ db : Database, db.HasCatalog lettersSchema →
  (query anyRow).check (fun _ c => Holds.inContext anyRow c) (ExecutionContext.initial db {})

/-- The conclusion observes the query directly in the initial context. -/
def initialContext : Prop := ∀ db : Database, db.HasCatalog lettersSchema →
  Holds.inContext anyRow (ExecutionContext.initial db {})

labelled_sql "post-reached" in #sql_check postReached
labelled_sql "post-context" in #sql_check postContext
labelled_sql "initial-context" in #sql_check initialContext
