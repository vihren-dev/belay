module

public import Belay.Sqlite.Model.Execution.State.Clock
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Resolution.Exec
import all Belay.Sqlite.Model.Execution.Claims.OutputRepr
import all Belay.Sqlite.Model.Execution.Claims.OutputTable
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output

public section

set_option doc.verso true

/-! The outputs of a script as text tables: each result as a table, with the names of its
columns, as the {lit}`sqlite3` shell shows them with {lit}`.mode column`, and each other output
as its {lit}`Repr` writes it ({lit}`OutputRepr.lean`). The names of the columns of each
statement come from its resolution on the connection before it. For example, a query of two
columns {lit}`id` and {lit}`customer` with one row is two lines, {lit}`id | customer` and
{lit}`1  | acme`. -/

namespace Belay.Sqlite.Model

/-- The names of the result columns of each statement, on the connection before it: the
connection that the run of the statements before it, with their values and the optional
clock, reaches ({name}`runScriptFrom`). A statement that does not resolve has none. -/
def scriptResultNames (context : ResolveContext) (clock : Option Clock) (connection : Connection)
    (statements : List (Syntax.Statement × List Value)) : List (List String) :=
  statements.zipIdx.map fun ((statement, _), index) =>
    let before := (runScriptFrom context clock 0 connection (statements.take index)).connection
    match resolveStatement context before.resolveState statement with
    | .ok (resolved, _) => resolved.resultNames
    | .error _ => []

/-- The lines of a table: the names, then one line for each row, each cell padded to the width
of its column, with {lit}`" | "` between the cells and no space at the end of a line. -/
def textTable (names : List String) (rows : List (List String)) : String :=
  let lines := names :: rows
  let widths := (List.range names.length).map fun column =>
    lines.foldl (fun width line => max width ((line[column]?.getD "").length)) 0
  let render := fun (line : List String) =>
    (" | ".intercalate ((line.zip widths).map fun (cell, width) => cell.pushn ' ' (width - cell.length))).trimAsciiEnd.toString
  "\n".intercalate (lines.map render)

/-- The output as text, with the names of the result columns: a result as a table
({name}`textTable`) of its rows in the order of {name}`sampleRows`; for {name}`Output.oneOf`, the
number of results and each result as a table; for {name}`Output.permitted`, its one result as a
table with a line that says that it is a result that SQLite may give; another output as its
{lit}`Repr` writes it. -/
def Output.table (names : List String) : Output → String
  | .rows found => textTable names ((sampleRows found).map (·.map Value.cellText))
  | .oneOf results => s!"one of {results.length} results:" ++
    String.join (results.map fun result => "\n\n" ++ textTable names ((sampleRows result).map (·.map Value.cellText)))
  | .permitted found => "a result that SQLite may give:\n\n" ++
    textTable names ((sampleRows found).map (·.map Value.cellText))
  | output@(.done _) | output@(.error _) | output@(.unmodeled _) => toString (repr output)

end Belay.Sqlite.Model
