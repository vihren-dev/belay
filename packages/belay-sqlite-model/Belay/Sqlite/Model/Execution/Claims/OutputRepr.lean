module

import all Init.Data.Repr -- shake: keep (Verso computes the hexadecimal digits)
import all Init.Data.String.Defs -- shake: keep (Verso checks the assembled string)
public import Belay.Sqlite.Model.Execution.State.Output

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

end Belay.Sqlite.Model
