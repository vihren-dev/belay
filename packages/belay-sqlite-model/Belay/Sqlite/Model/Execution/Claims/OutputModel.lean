module

public import Belay.Sqlite.Model.Bags.Exec
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Resolution.Exec
public import Belay.Sqlite.Model.Values.Exec -- shake: keep (ADR 0036 D4)
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Init.Data.Repr -- shake: keep (Verso computes the hexadecimal digits)
import all Init.Data.String.Defs -- shake: keep (Verso checks the assembled string)

public section

set_option doc.verso true

/-! How {lit}`#eval` shows an {name}`Belay.Sqlite.Model.Output`: each value as the literal that
gives it, and each tie group of a result by its sample ({name}`Belay.Sqlite.Model.Bags.Bag.sample`).
A group of one row shows as the row, and a group of more rows shows its rows in braces, because
SQLite does not promise their order. For example, the outputs of an UPDATE that changes one row
and of a query with one row show as {lit}`[done 1, rows [[1, 10]]]`, and a query without
{lit}`ORDER BY` that gives two rows shows as {lit}`rows [{["ada"], ["bob"]}]`. -/

namespace Belay.Sqlite.Model

/-- The bytes as hexadecimal digits, two for each byte. For example,
{assert}`hexBytes [10, 255] = "0aff"`. -/
def hexBytes (bytes : List UInt8) : String :=
  String.join (bytes.map fun byte =>
    let digits := Nat.toDigits 16 byte.toNat
    String.ofList (if digits.length < 2 then '0' :: digits else digits))

/-- The value as the literal that gives it: an integer as its digits, a text as a Lean string
literal, a REAL as SQLite's {lit}`quote` writes it ({name}`Resolved.quoteReal`, a text that reads
back as the same double, for example {lit}`1.0e-08`), NULL as {lit}`null`, and a BLOB as
{lit}`x'...'`, as in SQL. A
text whose bytes are not UTF-8 shows its bytes as {lit}`text x'...'`. For example, the value
{lean}`Value.text "acme".toUTF8.toList` shows as {lit}`"acme"`. -/
def Value.display : Value → Std.Format
  | .null => "null"
  | .integer value => repr value
  | .real bits => String.ofList ((Resolved.quoteReal (Float.ofBits bits)).map fun byte => Char.ofNat byte.toNat)
  | .text bytes => match String.fromUTF8? ⟨bytes.toArray⟩ with
    | some decoded => repr decoded
    | none => s!"text x'{hexBytes bytes}'"
  | .blob bytes => s!"x'{hexBytes bytes}'"

/-- A row as a list of values ({name}`Value.display`). -/
def displayRow (row : List Value) : Std.Format :=
  Std.Format.bracket "[" (.joinSep (row.map Value.display) ("," ++ .line)) "]"

/-- A ranked result as a list of its tie groups, each group by its sample
({name}`Bags.Bag.sample` by {name}`Resolved.rowOrder`): a group of one row as the row
({name}`displayRow`), and a group of more rows as its rows in braces. For example, one group of
the rows {lit}`["ada"]` and {lit}`["bob"]` shows as {lit}`[{["ada"], ["bob"]}]`. -/
def displayRanked (result : Bags.Ranked (List Value)) : Std.Format :=
  Std.Format.bracket "[" (.joinSep (List.map (fun group => match group.sample Resolved.rowOrder with
      | [row] => displayRow row
      | rows => Std.Format.bracket "{" (.joinSep (rows.map displayRow) ("," ++ Std.Format.line)) "}") result)
    ("," ++ .line)) "]"

/-- An output as the constructor name and its argument, without the namespace, each result as
{name}`displayRanked` shows it: for example {lit}`done 1`, {lit}`rows [[1, 10]]`,
{lit}`rows [{["ada"], ["bob"]}]`, {lit}`error 19`, {lit}`oneOf [[["ada"]], [["bob"]]]` and
{lit}`unmodeled "..."` and {lit}`permitted [["ada"]]`. -/
instance : Repr Output where
  reprPrec output _ := match output with
    | .rows result => "rows " ++ displayRanked result
    | .done changes => "done " ++ repr changes
    | .error code => "error " ++ repr code
    | .oneOf results => "oneOf " ++ Std.Format.bracket "[" (.joinSep (results.map displayRanked) ("," ++ .line)) "]"
    | .unmodeled reason => "unmodeled " ++ repr reason
    | .permitted result => "permitted " ++ displayRanked result

/-! This module formats values and outputs as rows of table text. -/

/-- The value as a cell of a table: a text as its characters, without quotes; NULL as
{lit}`NULL`; another value as {name}`Value.display` shows it. -/
def Value.cellText : Value → String
  | .null => "NULL"
  | .text bytes => match String.fromUTF8? ⟨bytes.toArray⟩ with
    | some decoded => decoded
    | none => s!"text x'{hexBytes bytes}'"
  | value@(.integer _) | value@(.real _) | value@(.blob _) => toString (Value.display value)

/-! The outputs of a script as text tables: each result as a table, with the names of its
columns, as the {lit}`sqlite3` shell shows them with {lit}`.mode column`, and each other output
as its {lit}`Repr` writes it. The names of the columns of each
statement come from its resolution on the connection before it. For example, a query of two
columns {lit}`id` and {lit}`customer` with one row is two lines, {lit}`id | customer` and
{lit}`1  | acme`. -/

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

/-! The row lists an application can read, and equivalence of observations of two outputs. -/

/-- A list of rows can be read from an output in the following cases.

* For {name}`Output.rows`, the ranked result admits the list under {name}`Bags.Ranked.arrange`.
* For {name}`Output.oneOf`, at least one member admits the list. An empty choice admits no list.
* For {name}`Output.permitted`, the sample or a result allowed by the statement predicate
  admits the list.
* A completion, an error and an unmodeled output admit no list.

For example, both orders of two unordered rows are readable. -/
def Output.Permits (permits : Bags.Ranked (List Value) → Prop) :
    Output → List (List Value) → Prop
  | .rows result, list => result.arrange list
  | .oneOf results, list => ∃ result ∈ results, result.arrange list
  | .permitted sample, list => sample.arrange list ∨ ∃ result, permits result ∧ result.arrange list
  | .done _, _ | .error _, _ | .unmodeled _, _ => False

/-- Decide list membership for a listed result or choice. At a permitted output, membership
uses the classical decision for the supplied meaning. -/
noncomputable instance (permits : Bags.Ranked (List Value) → Prop)
    (output : Output) (list : List (List Value)) : Decidable (output.Permits permits list) :=
  match output with
  | .rows result => inferInstanceAs (Decidable (result.arrange list))
  | .oneOf results => inferInstanceAs (Decidable (∃ result ∈ results, result.arrange list))
  | .permitted _ => Classical.propDecidable _
  | .done _ | .error _ | .unmodeled _ => isFalse (by exact id)

/-- The non-query observation of an output. A completion, error, unmodeled output or empty
choice keeps its identity. Each other output gives none, so an application compares those
outputs by the row lists it can read. -/
private def Output.nonQueryObservation (output : Output) : Option Output :=
  match output with
  | .rows _ | .oneOf (_ :: _) | .permitted _ => none
  | .done _ | .error _ | .unmodeled _ | .oneOf [] => some output

/-- Two outputs are equivalent when both conditions hold.

* A completion, error, unmodeled output or empty choice on either side requires the identical
  output on the other side. Otherwise both outputs are query results.
* For every row list, the first output permits it under the first predicate exactly when the
  second permits it under the second predicate ({name}`Output.Permits`).

For example, an unordered pair is equivalent to a choice of its two orders. -/
def Output.Equivalent (left right : Bags.Ranked (List Value) → Prop)
    (first second : Output) : Prop :=
  first.nonQueryObservation = second.nonQueryObservation ∧
    ∀ list, first.Permits left list ↔ second.Permits right list

end Belay.Sqlite.Model
