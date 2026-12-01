import Belay

open Belay.Sqlite Lean Elab

/-! The screen of {lit}`#sql_check` at a query whose step gives a permitted result
({lit}`Output.permitted`). The compiled tests cannot decide a claim about such a run, so the
search does not report a counterexample there: it reports that it cannot decide, on which
database, and what to do next. A run whose outputs list their results is screened in full, also
in a claim whose other runs are undecided. The test is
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
