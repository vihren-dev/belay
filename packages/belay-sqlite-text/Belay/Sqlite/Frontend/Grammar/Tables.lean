import Belay.Sqlite.Frontend.Grammar.Columns

set_option doc.verso true

/-! CREATE TABLE and ALTER TABLE ADD COLUMN. The port of the table part of
{lit}`belay/sqlite/syntax_definitions.py`: each production maps to one constructor without
reading the schema. Keep the TEMP keyword and schema name separate for resolution. -/

namespace Belay.Sqlite.Translation

open Belay.Sqlite.Model

/-- A key column list of plain names, without collation or expressions. With
AUTOINCREMENT only an alias can succeed, and its sort direction has no effect. -/
def sortNames (tree : SqlTree) (node : ParseNode) (autoIncrement := false) : TranslateM (Located (List Identifier)) := do
  let items ← leftList tree node [(3, ["expr", "sortorder", "nulls"]), (5, ["sortlist", "COMMA", "expr", "sortorder", "nulls"])]
  let names ← items.mapM fun item => do
    unless autoIncrement do absent (fromEnd item 2) "A sort order in a key"
    absent (last item) "NULLS FIRST or NULLS LAST"
    identifierName tree (← require tree (fromEnd item 3) ["ID"])[0]!
  return sequence names node.start node.stop

/-- A table PRIMARY KEY or UNIQUE constraint over plain column names, with its ON CONFLICT
algorithm and the AUTOINCREMENT flag for PRIMARY KEY, a CHECK with its constraint label,
and a FOREIGN KEY. -/
def tableConstraint (tree : SqlTree) (node : ParseNode) (current : Option String) :
    TranslateM (Located Syntax.TableConstraint) := do
  let parts := tree.children node
  match tree.symbols node with
  | ["CHECK", "LP", "expr", "RP", "onconf"] => check tree node parts current (.check · · ·)
  | ["FOREIGN", "KEY", "LP", "eidlist", "RP", "REFERENCES", "nm", "eidlist_opt", "refargs", "defer_subclause_opt"] =>
    foreignKey tree node parts
  | ["PRIMARY", "KEY", "LP", "sortlist", "autoinc", "RP", "onconf"] =>
    let autoIncrement := !parts[4]!.children.isEmpty
    let columns ← sortNames tree parts[3]! autoIncrement
    let algorithm ← constraintAlgorithm tree parts[6]!
    return composite (.primaryKey columns.value algorithm.value autoIncrement) node.start node.stop
      #[columns.span, algorithm.span, spanOf parts[4]!]
  | ["UNIQUE", "LP", "sortlist", "RP", "onconf"] =>
    let columns ← sortNames tree parts[2]!
    let algorithm ← constraintAlgorithm tree parts[4]!
    return composite (.unique columns.value algorithm.value) node.start node.stop #[columns.span, algorithm.span]
  | _ => unsupported node ("Unsupported table constraint; use PRIMARY KEY or UNIQUE over column names, " ++
      "CHECK or FOREIGN KEY")

/-- The table options {lit}`WITHOUT ROWID` and {lit}`STRICT`, each word in either ASCII case;
{lit}`strict` is present only when true. -/
def tableOptions (tree : SqlTree) (node : ParseNode) : TranslateM (Located Syntax.TableOptions) := do
  let mut withoutRowid := false
  let mut strict := false
  for item in ← leftList tree node [(1, ["table_option"]), (3, ["table_option_set", "COMMA", "table_option"])] do
    let option := last item
    let parts := tree.children option
    match tree.symbols option with
    | ["WITHOUT", "nm"] =>
      if asciiEqual (tree.text parts[1]!) "rowid" then withoutRowid := true
      else unsupported option "Unknown table option; use WITHOUT ROWID or STRICT"
    | ["nm"] =>
      if asciiEqual (tree.text parts[0]!) "strict" then strict := true
      else unsupported option "Unknown table option; use WITHOUT ROWID or STRICT"
    | _ => unsupported option "Unknown table option; use WITHOUT ROWID or STRICT"
  let parts := if strict then #[spanOf node, spanOf node] else #[spanOf node]
  return composite { withoutRowid, strict } node.start node.stop parts

/-- The table constraints of a {lit}`conslist`, with the constraint name in effect from the last
column until a comma between table constraints; the deferral clause of a FOREIGN KEY is a
{lit}`deferral` constraint after it. -/
def tableConstraints (tree : SqlTree) (listed : ParseNode) (last' : Option String) :
    TranslateM (Array (Located Syntax.TableConstraint)) := do
  let mut constraints : Array (Located Syntax.TableConstraint) := #[]
  let mut current := last'
  for item in ← leftList tree listed [(1, ["tcons"]), (3, ["conslist", "tconscomma", "tcons"])] do
    if item.size == 2 && !item[0]!.children.isEmpty then current := none
    let constraint := last item
    let parts := tree.children constraint
    if tree.symbols constraint == ["CONSTRAINT", "nm"] then
      current := some (constraintName tree parts[1]!)
    else
      constraints := constraints.push (← tableConstraint tree constraint current)
      let final := parts.back!
      if final.symbol == "defer_subclause_opt" && !final.children.isEmpty then
        constraints := constraints.push (deferral tree (tree.children final)[0]! .deferral)
  return constraints

/-- Keep the source range even if translation lacks an expression constructor.
Resolution can skip this query for a no-op. Syntax and resource errors
still fail the statement. Parameters already have their statement numbers. -/
private def materializedQuery (tree : SqlTree) (body : ParseNode) :
    TranslateM (Located (Option Syntax.Subquery) × Located (List Syntax.Subquery)) := do
  let scope ← get
  let action := statementSubqueries (queryClauses tree body)
  match action.run' { scope with materializing := true } with
  | .ok (clauses, items) =>
    let query := clauses.subquery (missing body.start body.stop) body.start body.stop
    return (query.present, sequence items body.start body.stop)
  | .error refusal =>
    if refusal.status != "UNSUPPORTED" then throw refusal
    return (missing body.start body.stop, sequence #[] body.start body.stop)

/-- Translate a table with column definitions or a query. Preserve qualification,
the TEMP keyword and IF NOT EXISTS for target resolution before source lookup. -/
def createTable (tree : SqlTree) (command : ParseNode) : TranslateM (Located Syntax.Statement) := do
  let parts := tree.children command
  let header ← require tree parts[0]! ["createkw", "temp", "TABLE", "ifnotexists", "nm", "dbnm"]
  let temporary := temporaryKeyword tree header[1]!
  let (tableName, schema) ← nameWithSchema tree header[4]! header[5]!
  if tree.symbols parts[1]! == ["AS", "select"] then
    let (query, items) ← materializedQuery tree (tree.children parts[1]!)[1]!
    return composite (.createTableAs tableName.value query.value items.value
        (!header[3]!.children.isEmpty) schema.value temporary.value) command.start command.stop
      #[tableName.span, query.span, items.span, spanOf header[3]!, schema.span, temporary.span]
  let body ← require tree parts[1]! ["LP", "columnlist", "conslist_opt", "RP", "table_option_set"]
  let mut columns : Array (Located Syntax.ColumnDefinition) := #[]
  let mut current : Option String := none
  for item in ← leftList tree body[1]! [(2, ["columnname", "carglist"]), (4, ["columnlist", "COMMA", "columnname", "carglist"])] do
    let (definition, named) ← columnDefinition tree (fromEnd item 2) (last item)
    columns := columns.push definition
    current := named
  let constraints ← if body[2]!.children.isEmpty then pure #[] else
    tableConstraints tree (← require tree body[2]! ["COMMA", "conslist"])[1]! current
  let columnList := sequence columns body[1]!.start body[1]!.stop
  let constraintList := sequence constraints body[2]!.start body[2]!.stop
  let options ← tableOptions tree body[4]!
  return composite (.createTable tableName.value columnList.value constraintList.value options.value
      (!header[3]!.children.isEmpty) schema.value temporary.value) command.start
    command.stop #[tableName.span, columnList.span, constraintList.span, options.span, spanOf header[3]!, schema.span, temporary.span]

/-- {lit}`ALTER TABLE ADD [COLUMN]` with an optional table schema. -/
def addColumn (tree : SqlTree) (command : ParseNode) : TranslateM (Located Syntax.Statement) := do
  let parts ← require tree command ["ALTER", "TABLE", "add_column_fullname", "ADD", "kwcolumn_opt", "columnname", "carglist"]
  let full := (← require tree parts[2]! ["fullname"])[0]!
  let (tableName, schema) ← fullName tree full
  let (column, _) ← columnDefinition tree parts[5]! parts[6]!
  return composite (.addColumn tableName.value column.value schema.value) command.start command.stop
    #[tableName.span, column.span, schema.span]

end Belay.Sqlite.Translation
