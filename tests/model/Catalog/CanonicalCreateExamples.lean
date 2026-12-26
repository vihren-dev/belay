import Belay.Sqlite.Model

set_option doc.verso true

/-! Check the SQL stored for an inferred schema, including quoting and line breaks. -/

namespace Belay.Sqlite.Model

/-- Check {name}`CatalogTable.canonicalCreateSql` on plain CTAS columns inferred from a query, as observed in the
SQLite 3.51.0 schema after creation. -/
private def rendered (name : String) (columns : List (String × Option String)) : String :=
  let table : CatalogTable := { columns := columns.map fun (label, ty) =>
    { name := .ofString label, declaredType := ty } }
  table.canonicalCreateSql (.ofString name)

-- Schema text quotes a mixed-case keyword, initial digit, embedded quote and empty alias.
#guard rendered "SeLeCt" [("1x", none), ("a\"b", none), ("", none)] ==
  "CREATE TABLE \"SeLeCt\"(\"1x\",\"a\"\"b\",\"\")"

-- BLOB adds no type. The other four inferred types retain SQLite's short spellings.
#guard rendered "a\"b" [("i", some "INT"), ("t", some "TEXT"), ("n", some "NUM"),
    ("r", some "REAL"), ("b", none)] ==
  "CREATE TABLE \"a\"\"b\"(i INT,t TEXT,n NUM,r REAL,b)"

-- SQLite leaves boolean names and the optional WITHIN keyword bare in this build.
#guard rendered "TRUE" [("within", none), ("_", none), ("x$y", none)] ==
  "CREATE TABLE TRUE(within,_,\"x$y\")"

-- A budget of 49 bytes fits on one line.
#guard rendered "t" [("123456789012345678901234567890123456789", none)] ==
  "CREATE TABLE t(\"123456789012345678901234567890123456789\")"

-- One more UTF-8 byte reaches 50 despite the same number of characters.
#guard rendered "u" [("12345678901234567890123456789012345678é", none)] ==
  "CREATE TABLE u(\n  \"12345678901234567890123456789012345678é\"\n)"

-- Each column after the first gets a comma before the newline.
#guard rendered "order" [("rowid", none), ("", none), ("x$y", none), ("Ö", none),
    ("always", none)] ==
  "CREATE TABLE \"order\"(\n  rowid,\n  \"\",\n  \"x$y\",\n  \"Ö\",\n  \"always\"\n)"

end Belay.Sqlite.Model
