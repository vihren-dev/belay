import PermittedOrderCases

set_option doc.verso true

/-! A program that continues after a query whose step gives a permitted result
({lit}`Output.permitted`). {lit}`sql_run` replaces the check of the permitted read with a goal over
the meaning of the query, and runs the rest of the program inside that goal; {lit}`sql_select`
then proves the claim about the permitted result from the meaning. -/

namespace PermittedProgramCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open PermittedOrderCases

/-- The count of the rows of {lit}`t`. -/
def countScript : Script := sql r"SELECT count(*) FROM t"

/-- The program: the permitted read {name}`concatScript`, then the count of the rows, with both
results. -/
def concatThenCount : Sql (Except Nat (List (List Value)) × Except Nat (List (List Value))) := do
  let joined ← query concatScript
  let counted ← query countScript
  pure (joined, counted)

/-- For each run of the program from the initial context, the first query gives a list of one
row. -/
theorem concat_one_row :
    concatThenCount.check (fun result _ =>
      match result.1 with | .ok rows => rows.length = 1 | .error _ => False)
      (ExecutionContext.initial tie {}) := by
  sql_run
  all_goals sql_select

/-- For each run of the program from the initial context, the second query, which runs after the
permitted read, gives the count 2. {lit}`sql_run` reads the permitted read with
{name}`Sql.check_query_meaning`; at the context after it, evaluation gives the rows of the count
read ({name}`Sql.check_query_of_rows`), and {lit}`sql_select` proves the rest. -/
theorem count_after_concat :
    concatThenCount.check (fun result _ => result.2 = .ok [[.integer 2]])
      (ExecutionContext.initial tie {}) := by
  sql_run
  all_goals sql_select

/-- For each run of the program from the initial context, no output of the trace is an error.
The post reads the outputs of the context: the output of the permitted read shows a result that
the meaning permits ({name}`Model.Output.Shows`), and the second read gives rows. -/
theorem outputs_without_error :
    concatThenCount.check (fun _ ctx => ∀ output ∈ ctx.outputs, output.isError = false)
      (ExecutionContext.initial tie {}) := by
  sql_run
  all_goals
    intro output member
    simp only [ExecutionContext.initial, List.nil_append, List.mem_append, List.mem_singleton]
      at member
    rcases member with rfl | rfl
    · exact shows.isError_endsRun.1
    · rfl

/-- One row of {lit}`t` in the order of the key: the two rows tie, so SQLite may give either. -/
def firstScript : Script := sql r"SELECT v FROM t ORDER BY k LIMIT 1"

/-- The program: the permitted read {name}`concatScript`, then one row of the tie. -/
def concatThenFirst : Sql (Except Nat (List (List Value))) := do
  let _ ← query concatScript
  query firstScript

/-- For each run of the program from the initial context, no output of the trace is an error.
The output of the second read is a choice between two listed results
({name}`Model.Output.oneOf`), so evaluation gives no rows of one result: {lit}`sql_run` reads it
with {name}`Sql.check_query_meaning` too, and the post holds for each output that the rule allows
({name}`Model.Output.Shows`). -/
theorem first_without_error :
    concatThenFirst.check (fun _ ctx => ∀ output ∈ ctx.outputs, output.isError = false)
      (ExecutionContext.initial tie {}) := by
  sql_run
  all_goals
    intro output member
    simp only [ExecutionContext.initial, List.nil_append, List.mem_append, List.mem_singleton]
      at member
    rcases member with rfl | rfl <;> exact (Model.Output.Shows.isError_endsRun ‹_›).1

/-- The resolved query {lit}`SELECT count(*), count(value) FROM t`: one group of all the rows of
the first table, with two counts. -/
def countsQuery : Model.Resolved.Query :=
  { sources := [.first 0], filter := none, aggregate := true, groupBy := [],
    columns := [.aggregate .countRows, .aggregate (.count (.column 0))],
    names := ["count(*)", "count(value)"], orderBy := [], offset := 0, limit := none }

/-- For every clock value, counters, list of values, database and initial database, the statement
of {name}`countsQuery` gives no permitted sample ({name}`Model.Resolved.Query.permittedOn` is
none): a count has one value in every order of the rows, so the statement lists its results. The
tactic {lit}`sql_listed` proves it for all source rows. -/
theorem counts_listed (clock : Int) (counters : Model.Counters) (parameters : List Value)
    (database : Model.Database) (initial : Option Model.Database) :
    countsQuery.permittedOn clock counters parameters database [] initial = none := by
  sql_listed [countsQuery]

end PermittedProgramCases

#print axioms PermittedProgramCases.concat_one_row
#print axioms PermittedProgramCases.count_after_concat
#print axioms PermittedProgramCases.outputs_without_error
#print axioms PermittedProgramCases.first_without_error
#print axioms PermittedProgramCases.counts_listed
#print axioms Belay.Sqlite.Sql.check_exec_permitted
#print axioms Belay.Sqlite.Sql.succeedsFrom_permitted
#print axioms Belay.Sqlite.check_query_permitted_iff
#print axioms Belay.Sqlite.Sql.check_query_meaning
#print axioms Belay.Sqlite.Sql.check_query_ready_catalog
#print axioms Belay.Sqlite.Connection.readyRead_of_catalog
#print axioms Belay.Sqlite.Script.outputOn_ready_catalog
#print axioms Belay.Sqlite.queryResult_of_shows
#print axioms Belay.Sqlite.Sql.check_query_of_rows
#print axioms Belay.Sqlite.Sql.listsOutputsFrom_iff
