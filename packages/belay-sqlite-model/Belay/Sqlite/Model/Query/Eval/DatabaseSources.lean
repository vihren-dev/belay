module

import Belay.Sqlite.Model.Query.Calm.PragmaRun
import Belay.Sqlite.Model.Query.Eval.QueryJoins
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The source rows of a query (ADR 0013, D5): its sources joined in written order, as
SQLite's nested loop does, from the one row with no cells. A table, also one of the initial database, gives its rows in rowid
order; {lit}`json_each` gives its rows over the values of its arguments on each row so far
(ADR 0012, amendment 5, slice 6d). A {lit}`json_each` call that fails gives no rows here,
and makes the fault of the source {lit}`may`: SQLite reports it when it scans the
source, so the supported-subset check refuses a statement in which it may fail. -/

namespace Belay.Sqlite.Model.Resolved

/-- The rows so far joined with one more source ({name}`QuerySource.joinTable`); none for a table that
the database does not have, a table of the optional initial database {lit}`initial` that it does not have
(none outside a two-state observation), a derived source whose run fails or has uncertain complete rows,
and a pragma whose rows the model does not give ({name}`PragmaRows.rowsOn`). A table of the
initial database never reads {lit}`database`, and a table of {lit}`database` never reads {lit}`initial`. A derived source
uses the statement's indexed evaluator with the enclosing query's cells. The rows of
a {lit}`json_each` source are its rows over each row so far ({name}`joinRow`); resolution
refuses it as the right operand of a right or full join, where this gives the rows of an
inner or left join. -/
def QuerySource.join (context : EvalContext) (database : Database) (initial : Option Database) (state : SourceRows)
    (join : QuerySource) : Option SourceRows :=
  match join.source with
  | .table position => (database.table position).map (QuerySource.joinTable context state join)
  | .initialTable position => (initial.bind (·.table position)).map (QuerySource.joinTable context state join)
  | .each json path =>
    let results := state.rows.map fun row => (row, Json.eachRows (json.eval context row) (path.map (·.eval context row)))
    let failed := results.any fun (_, result) => match result with
      | .ok _ => false
      | .error _ => true
    some { state with
      rows := results.flatMap (fun (row, result) => joinRow context join eachWidth (result.toOption.getD []) row),
      width := state.width + eachWidth,
      fault := if failed then state.fault.join .may else state.fault }
  | .subquery index width =>
    let run := context.subqueries index state.outer
    if run.fault != .none || run.ending != .done || !run.sourceCertain then none
    else some { state with
      rows := joinRows context state.width state.rows join width run.rows state.outer,
      width := state.width + width }
  | .pragma pragma => (pragma.rowsOn database).map fun rows =>
    { state with
      rows := joinRows context state.width state.rows join pragma.width rows state.outer,
      width := state.width + pragma.width }

/-- The source rows of a query over a database: its sources joined in written order
({name}`QuerySource.join`) from the one row with no cells, which is the source of a query
without {lit}`FROM`; none when a table is missing. The optional {lit}`initial` database is the one that the
sources of the initial origin read; use none outside a two-state observation. -/
def Query.source (context : EvalContext) (query : Query) (database : Database) (initial : Option Database := none) :
    Option SourceRows :=
  query.sources.foldlM (QuerySource.join context database initial) { rows := [[]], width := 0, fault := .none }

end Belay.Sqlite.Model.Resolved
