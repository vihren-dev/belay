module

public import Belay.Sqlite.Model.Catalog.CatalogData

public section

set_option doc.verso true

/-! Schema text for CREATE TABLE AS SELECT in SQLite 3.51.0 (ADR 0037). -/

namespace Belay.Sqlite.Model

/-- The 147 keywords from {lit}`tool/mkkeywordhash.c` enabled in the reference build.
SQLite accepts some as names in context but quotes them all in schema text.
The optional ordered-set aggregate keyword {lit}`within` is disabled. SQLite also
leaves the boolean names {lit}`true` and {lit}`false` bare. -/
private def schemaKeywords : List String :=
  ["abort", "action", "add", "after", "all", "alter", "always", "analyze", "and", "as", "asc", "attach",
    "autoincrement", "before", "begin", "between", "by", "cascade", "case", "cast", "check", "collate",
    "column", "commit", "conflict", "constraint", "create", "cross", "current", "current_date",
    "current_time", "current_timestamp", "database", "default", "deferrable", "deferred", "delete",
    "desc", "detach", "distinct", "do", "drop", "each", "else", "end", "escape", "except", "exclude",
    "exclusive", "exists", "explain", "fail", "filter", "first", "following", "for", "foreign",
    "from", "full", "generated", "glob", "group", "groups", "having", "if", "ignore", "immediate", "in",
    "index", "indexed", "initially", "inner", "insert", "instead", "intersect", "into", "is", "isnull",
    "join", "key", "last", "left", "like", "limit", "match", "materialized", "natural", "no", "not",
    "nothing", "notnull", "null", "nulls", "of", "offset", "on", "or", "order", "others", "outer", "over",
    "partition", "plan", "pragma", "preceding", "primary", "query", "raise", "range", "recursive",
    "references", "regexp", "reindex", "release", "rename", "replace", "restrict", "returning", "right",
    "rollback", "row", "rows", "savepoint", "select", "set", "table", "temp", "temporary", "then", "ties",
    "to", "transaction", "trigger", "unbounded", "union", "unique", "update", "using", "vacuum",
    "values", "view", "virtual", "when", "where", "window", "with", "without"]

/-- SQLite's {lit}`identPut` accepts nonempty ASCII letters, digits and underscores
with a nondigit first byte. Quote every other name and every keyword. -/
private def schemaIdentifier (name : Identifier) : String :=
  let text := name.text
  let startsBare := name.bytes.head?.any fun b => !Json.isAsciiDigit b
  if startsBare && Json.isAllAlphanumeric name.bytes && !schemaKeywords.contains text.toLower then text
  else "\"" ++ text.replace "\"" "\"\"" ++ "\""

/-- SQLite's {lit}`identLength` reserves both outer quotes even for bare names.
An embedded quote needs an extra byte because the output doubles it. -/
private def schemaNameBudget (name : Identifier) : Nat :=
  name.bytes.length + name.bytes.count 34 + 2

/-- The inferred declared type already has SQLite's CTAS spelling. Blob affinity
and absent affinity both leave the column name on its own. -/
private def schemaColumn (column : CatalogColumn) : String :=
  schemaIdentifier column.name ++ (column.declaredType.map (" " ++ ·)).getD ""

/-- The schema SQL that SQLite's {lit}`createTableStmt` writes for a fresh table
inferred from a query. Supply its unqualified name and its inferred plain columns.
For example, one integer column {lit}`i` in {lit}`t` gives {lit}`CREATE TABLE t(i INT)`.
SQLite wraps at 50 estimated bytes, allowing five bytes per type even if absent. -/
def CatalogTable.canonicalCreateSql (table : CatalogTable) (name : Identifier) : String :=
  let budget := table.columns.foldl (fun n column => n + schemaNameBudget column.name + 5)
    (schemaNameBudget name)
  let columns := table.columns.map schemaColumn
  let body := if budget < 50 then String.intercalate "," columns
    else "\n  " ++ String.intercalate ",\n  " columns ++ "\n"
  "CREATE TABLE " ++ schemaIdentifier name ++ "(" ++ body ++ ")"

end Belay.Sqlite.Model
