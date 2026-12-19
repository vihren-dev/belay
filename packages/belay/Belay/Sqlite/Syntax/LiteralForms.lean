import Lean.Elab.Term

set_option doc.verso true

/-! SQL literals and file commands share these syntax forms and option checks.
Programs and checked commands supply their own elaborators. -/

namespace Belay.Sqlite

open Lean Elab Term

/-- The setting {lit}`section := "up"` of {lit}`sql_file`. -/
syntax sqlFileSection := &"section" " := " str

/-- The setting {lit}`against := db` of {lit}`sql_file` and {lit}`sql_module`. -/
syntax sqlFileAgainst := &"against" " := " term

/-- A parenthesized setting of {lit}`sql_file`. The parenthesis is shared by both settings, so
that a second setting after the first parses. -/
syntax sqlFileOption := " (" (sqlFileSection <|> sqlFileAgainst) ")"

/-- The parenthesized {lit}`(against := db)` of {lit}`sql_module`. -/
syntax sqlFileAgainstOption := " (" sqlFileAgainst ")"

/-- {lit}`sql_file "sql/schema.sql"`: the script of the statements of the file, whose path is
relative to the package that owns the Lean source. Parameters, including {lit}`$name`, are
arguments of type {lit}`Value`, in the order of first appearance. A file with migration direction
markers is selected with {lit}`(section := "up")` or {lit}`(section := "down")`. The file is
read and translated while the Lean file elaborates; an edit to it needs a rebuild, or a restart
of the Lean file in the editor. -/
syntax (name := sqlFileTerm) "sql_file " str sqlFileOption* : term

/-- The options of a {lit}`sql_file` form: at most one section and one database. -/
def fileOptions (options : Array Syntax) : TermElabM (Option Syntax × Option Syntax) := do
  let mut section_ := none
  let mut against := none
  for option in options do
    let setting := option[1]
    if setting.getKind == ``sqlFileSection then
      if section_.isSome then throwErrorAt option "the section is given twice; remove one (section := ...) option"
      section_ := some setting[2]
    else
      if against.isSome then throwErrorAt option "the database is given twice; remove one (against := ...) option"
      against := some setting[2]
  return (section_, against)

/-- {lit}`sql "SQL"`: the script of the statements of the SQL text. For example,
{lit}`sql r"BEGIN; COMMIT"` is a script of two statements. A parameter {lit}`$x` gets the value of
the Lean variable {lit}`x`, coerced to {lit}`Value`. Each other parameter, {lit}`?`, {lit}`?NNN`,
{lit}`:name`, {lit}`@name` or {lit}`#name`, is an explicit argument of type {lit}`Value`, in the
order of the first appearance: {lit}`sql r"UPDATE t SET a = :a WHERE id = :id"` has the type
{lit}`(a id : Value) → Script`. A name gives the argument of that name, and {lit}`?5` gives
{lit}`p5`. A file that imports the surface reads {lit}`sql` as this keyword, so a name
{lit}`sql` there is written {lit}`«sql»`. -/
syntax:max (name := sqlTerm) "sql " str : term

/-- {lit}`db! "SQL"`: the database that the statements of the SQL text build on the empty
database, as {lit}`(Database.Raw.run {} (sql "SQL")).connection.state.database` gives it. For
example, {lit}`db! r"CREATE TABLE t(a); INSERT INTO t VALUES (1)"` is a database with the table
{lit}`t` and one row. Use {lit}`Database.empty` for a database without tables. -/
syntax (name := dbBangTerm) "db! " str : term

/-- {lit}`sql! db "SQL"`: the script of the statements of the SQL text, as {lit}`sql "SQL"`
gives it, after a check of the statements against the database {lit}`db`, which must have a
value while the file elaborates. The term does not use {lit}`db`, so
{lit}`sql! db r"..."` and {lit}`sql r"..."` are equal by {lit}`rfl`. Use {lit}`sql` for a script
that runs on a database that is a variable. -/
syntax:max (name := sqlBangTerm) "sql! " term:max str : term

/-- {lit}`sql_module Queries from "sql/queries.sql"`: define {lit}`Queries.id` for each statement
that follows a {lit}`-- name: id` marker, with an optional ignored sqlc suffix such as {lit}`:one`.
The ordinary comment lines directly after the marker are the definition's documentation. A
statement without a name, an entry without exactly one statement, a duplicate name or a name
that is already declared is an error; a file with direction markers is refused. With
{lit}`(against := db)` each statement is checked against the database separately, so that no
statement sees another's schema changes. -/
syntax (name := sqlModuleCommand) "sql_module " ident " from " str (sqlFileAgainstOption)? : command

end Belay.Sqlite
