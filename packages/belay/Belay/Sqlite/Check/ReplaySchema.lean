import Belay.Sqlite.Check.ReplayValues

set_option doc.verso true

/-! Print stored SELECT bodies and their indexed subqueries for view reconstruction.
Replay validates the reconstructed database before it reports a counterexample. -/

namespace Belay.Sqlite.Replay

open Belay.Sqlite.Model

/-- A comma-separated list of quoted column names, with parentheses. -/
def columnListSql (columns : List Identifier) : Option String := do
  return "(" ++ String.intercalate ", " (← columns.mapM identifier) ++ ")"

/-- The optional AS alias of a table or result column. -/
private def aliasSql (alias : Option Identifier) : Option String := do
  let name ← alias.mapM identifier
  return (name.map (" AS " ++ ·)).getD ""

/-- Render a source, including its optional schema, subquery, function arguments and alias. -/
private def sourceSql (query : Nat → Option String) (source : Syntax.TableReference) : Option String := do
  let name ← match source.query with
    | some index => pure <| "(" ++ (← query index) ++ ")"
    | none => do
      let schema ← source.schema.mapM identifier
      let args ← source.arguments.mapM (List.mapM (syntaxExprSql query))
      pure <| (schema.map (· ++ ".")).getD "" ++ (← identifier source.table) ++
        (args.map fun items => "(" ++ String.intercalate ", " items ++ ")").getD ""
  return name ++ (← aliasSql source.alias)

/-- Render one result column. Preserve the original expression text when available because
SQLite also uses it as the column name. -/
private def resultSql (query : Nat → Option String) : Syntax.ResultColumn → Option String
  | .star => some "*"
  | .sourceStar name => return (← identifier name) ++ ".*"
  | .expression expr alias source => do
    let value ← if source.text.isEmpty then syntaxExprSql query expr else pure source.text
    return value ++ (← aliasSql alias)

/-- Append an optional clause whose contents have already been rendered. -/
private def clauseSql (keyword : String) (contents : Option String) : String :=
  (contents.map ((" " ++ keyword ++ " ") ++ ·)).getD ""

/-- The query body and its ordering, using the supplied lookup for nested SELECTs. -/
private def selectSql (query : Nat → Option String) (body : Syntax.Subquery) : Option String := do
  let expr := syntaxExprSql query
  let main ← match body.compound with
    | some compound => do
      let parts ← compound.rest.mapM fun (op, index) => do
        let keyword := match op with
          | .unionAll => "UNION ALL" | .union => "UNION" | .intersect => "INTERSECT" | .except => "EXCEPT"
        return keyword ++ " " ++ (← query index)
      pure <| String.intercalate " " ((← query compound.first) :: parts)
    | none => do
      let mut sql := "SELECT " ++ (if body.distinct then "DISTINCT " else "") ++
        String.intercalate ", " (← body.columns.mapM (resultSql query))
      sql := sql ++ clauseSql "FROM" (← body.source.mapM (sourceSql query))
      for join in body.joins do
        let words := join.operator ++ ["JOIN", ← sourceSql query join.source]
        sql := sql ++ " " ++ String.intercalate " " words ++ clauseSql "ON" (← join.condition.mapM expr) ++
          clauseSql "USING" (← join.usingColumns.mapM columnListSql)
      sql := sql ++ clauseSql "WHERE" (← body.filter.mapM expr)
      unless body.groupBy.isEmpty do
        sql := sql ++ " GROUP BY " ++ String.intercalate ", " (← body.groupBy.mapM expr)
      pure <| sql ++ clauseSql "HAVING" (← body.having.mapM expr)
  let order ← body.orderBy.mapM fun term => do
    return (← expr term.expression) ++ (if term.descending then " DESC" else "")
  return main ++ (if order.isEmpty then "" else " ORDER BY " ++ String.intercalate ", " order) ++
    clauseSql "LIMIT" (← body.limit.mapM expr) ++ clauseSql "OFFSET" (← body.offset.mapM expr)

/-- Rebuild a SELECT and the WITH definitions declared in its scope. Each descent consumes
one unit of fuel so a cyclic index in a computed catalog cannot loop. -/
def querySql (queries : List Syntax.Subquery) (parent : Option Nat) (body : Syntax.Subquery) :
    Nat → Option String
  | 0 => none
  | fuel + 1 => do
    let nested := fun index => do querySql queries (some index) (← queries[index]?) fuel
    let mut definitions := []
    for (item, index) in queries.zipIdx do
      if item.parent == parent then
        if let some common := item.commonTable then
          let columns ← common.columns.mapM columnListSql
          definitions := ((← identifier common.name) ++ columns.getD "" ++ " AS (" ++ (← nested index) ++ ")") :: definitions
    let withClause := if definitions.isEmpty then "" else "WITH " ++ String.intercalate ", " definitions.reverse ++ " "
    return withClause ++ (← selectSql nested body)

/-- Propose a CREATE VIEW statement from its catalog entry, including explicit output names
and nested queries. Reconstruction validates the stored expression text and positions. -/
def viewSql (name : Identifier) (view : CatalogView) : Option String := do
  let columns ← view.columns.mapM columnListSql
  return "CREATE VIEW " ++ (← identifier name) ++ columns.getD "" ++ " AS " ++
    (← querySql view.subqueries none view.query (view.subqueries.length + 1)) ++ ";\n"

/-! Print trigger events, conditions and body statements for catalog reconstruction.
Replay validates the reconstructed database before it reports a counterexample. -/

/-- The SQL name of the conflict algorithm in a catalog definition or trigger statement. -/
def conflictSql : ConflictAlgorithm → String
  | .abort => "ABORT"
  | .fail => "FAIL"
  | .rollback => "ROLLBACK"
  | .ignore => "IGNORE"
  | .replace => "REPLACE"

/-- Look up an indexed subquery in a trigger's body statement. -/
private def bodyExpr (queries : List Syntax.Subquery) : Syntax.Expr → Option String :=
  syntaxExprSql fun index => do querySql queries (some index) (← queries[index]?) queries.length

/-- The SET assignments and optional WHERE clause of an UPDATE, including an upsert action. -/
private def updateSql (expr : Syntax.Expr → Option String) (assignments : List (Identifier × Syntax.Expr))
    (filter : Option Syntax.Expr) : Option String := do
  let pairs ← assignments.mapM fun (name, value) => do pure <| (← identifier name) ++ " = " ++ (← expr value)
  let condition ← filter.mapM expr
  return " SET " ++ String.intercalate ", " pairs ++ (condition.map (" WHERE " ++ ·)).getD ""

/-- A trigger's UPSERT clause with its target and action. -/
private def upsertSql (expr : Syntax.Expr → Option String) (clause : Syntax.ConflictClause) : Option String := do
  let columns ← clause.target.mapM columnListSql
  let action ← match clause.action with
    | .nothing => pure "DO NOTHING"
    | .update assignments condition => pure <| "DO UPDATE" ++ (← updateSql expr assignments condition)
  return " ON CONFLICT" ++ columns.getD "" ++ " " ++ action

/-- Render one statement of the trigger, retaining the subqueries of that statement. -/
private def bodySql : Syntax.BodyStatement → Option String
  | .insert table columns rows conflicts algorithm queries => do
    let expr := bodyExpr queries
    let names ← columns.mapM columnListSql
    let values ← rows.mapM fun row => do pure <| "(" ++ String.intercalate ", " (← row.mapM expr) ++ ")"
    return "INSERT" ++ (algorithm.map ((" OR " ++ ·) ∘ conflictSql)).getD "" ++ " INTO " ++
      (← identifier table) ++ names.getD "" ++ (if values.isEmpty then " DEFAULT VALUES" else
      " VALUES " ++ String.intercalate ", " values) ++ String.join (← conflicts.mapM (upsertSql expr))
  | .update table assignments condition queries => do
    return "UPDATE " ++ (← identifier table) ++ (← updateSql (bodyExpr queries) assignments condition)
  | .delete table condition queries => do
    let filter ← condition.mapM (bodyExpr queries)
    return "DELETE FROM " ++ (← identifier table) ++ (filter.map (" WHERE " ++ ·)).getD ""
  | .select columns source joins filter groupBy orderBy limit offset queries having distinct =>
    querySql queries none
      { columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none, having, distinct }
      (queries.length + 1)

/-- Propose a CREATE TRIGGER statement with its original event, WHEN condition and body. -/
def triggerSql (name : Identifier) (trigger : CatalogTrigger) : Option String := do
  let event ← match trigger.event with
    | .insert => pure "INSERT"
    | .delete => pure "DELETE"
    | .update [] => pure "UPDATE"
    | .update columns => pure <| "UPDATE OF " ++ String.intercalate ", " (← columns.mapM identifier)
  let condition ← trigger.condition.mapM (bodyExpr [])
  let statements ← trigger.body.mapM bodySql
  let time := match trigger.time with | .before => "BEFORE" | .after => "AFTER"
  return "CREATE TRIGGER " ++ (← identifier name) ++ " " ++ time ++ " " ++ event ++ " ON " ++
    (← identifier trigger.table) ++ (condition.map (" WHEN " ++ ·)).getD "" ++ " BEGIN " ++
    String.intercalate "; " statements ++ "; END;\n"

/-! Reconstruct table definitions and indexes from the catalog, including their constraints.
Replay validates the reconstructed database before it reports a counterexample. -/

/-- The conflict clause of a table or column constraint. -/
private def conflictClause (algorithm : Option ConflictAlgorithm) : String :=
  (algorithm.map ((" ON CONFLICT " ++ ·) ∘ conflictSql)).getD ""

/-- The local column names for a table-level constraint. Their spelling matters to later DROP COLUMN.
Use an alternative ASCII spelling when the original table recorded a non-exact name. -/
private def positionsSql (table : CatalogTable) (positions : List Nat) (autoIncrement := false) : Option String := do
  let names ← positions.mapM fun index => do
    let name := (← table.columns[index]?).name
    if table.exactNames then pure name else
      pure (Identifier.ofString (if name.text.toUpper != name.text then name.text.toUpper else name.text.toLower))
  if autoIncrement then
    let [name] := names | none
    return "(" ++ (← identifier name) ++ " AUTOINCREMENT)"
  columnListSql names

/-- The REFERENCES part shared by column and table foreign keys. -/
private def referencesSql (key : ForeignKey) : Option String := do
  let columns ← if key.referenced.isEmpty then pure "" else columnListSql key.referenced
  return "REFERENCES " ++ (← identifier key.table) ++ columns ++ " ON DELETE " ++ key.onDelete.sqlName ++
    " ON UPDATE " ++ key.onUpdate.sqlName ++ (if key.deferred then " DEFERRABLE INITIALLY DEFERRED" else "")

/-- An unnamed CHECK retains its expression text and token spans. A named CHECK retains its
name and resolved expression. Both determine the label SQLite reports on failure. -/
private def checkSql (table : CatalogTable) (check : CheckConstraint) : Option String := do
  match check.source with
  | some source => return "CHECK (" ++ source.text ++ ")"
  | none => return "CONSTRAINT " ++ (← identifier (Identifier.ofString check.label)) ++
      " CHECK (" ++ (← resolvedExprSql table check.condition) ++ ")"

/-- The UNIQUE algorithm at a key position, or none for an omitted ON CONFLICT. -/
private def uniqueAlgorithm (table : CatalogTable) (idx : Nat) : Option ConflictAlgorithm :=
  table.uniqueAlgorithms[idx]?.join

/-- Render a column, including the key constraints that must be declared inline to reproduce
SQLite's descending primary keys and the catalog's inline UNIQUE positions. -/
private def columnSql (table : CatalogTable) (column : CatalogColumn) (index : Nat) : Option String := do
  let declared ← column.declaredType.mapM (identifier ∘ Identifier.ofString)
  let mut parts := [← identifier column.name] ++ declared.toList
  if column.notNull then
    parts := parts ++ ["NOT NULL" ++ conflictClause (if column.notNullAlgorithm == .abort then none else some column.notNullAlgorithm)]
  if table.primaryKeyDescending && table.primaryKey == [index] then
    parts := parts ++ ["PRIMARY KEY DESC" ++ conflictClause table.primaryKeyAlgorithm]
  if table.inlineUnique.contains index then
    let algorithm := (table.uniqueKeys.idxOf? [index]).bind (uniqueAlgorithm table)
    parts := parts ++ ["UNIQUE" ++ conflictClause algorithm]
  if let some d := column.defaultValue then
    -- A closing parenthesis or the next constraint must survive a trailing line comment.
    let source := if d.sourceText.contains "--" then d.sourceText ++ "\n" else d.sourceText
    let text := match d.form with
      | .expression _ | .negatedBoolean _ => "(" ++ source ++ ")"
      | .literal .. | .clock _ => source
    parts := parts ++ ["DEFAULT " ++ text]
  if column.explicitCollation || column.collation != .binary then
    parts := parts ++ ["COLLATE " ++ column.collation.sqlName]
  parts := parts ++ (← column.checks.mapM (checkSql table)) ++
    (← column.foreignKeys.mapM referencesSql)
  if let some gen := column.generated then
    parts := parts ++ ["AS (" ++ (← resolvedExprSql table gen.expression) ++ ") " ++
      (if gen.stored then "STORED" else "VIRTUAL")]
  return String.intercalate " " parts

/-- Propose a CREATE TABLE statement with the catalog's column constraints, key order,
foreign keys, AUTOINCREMENT, STRICT and WITHOUT ROWID options. -/
def tableSql (name : Identifier) (table : CatalogTable) : Option String := do
  let mut definitions ← table.columns.zipIdx.mapM fun (column, index) => columnSql table column index
  let primary ← if table.primaryKey.isEmpty || table.primaryKeyDescending then pure [] else
    pure ["PRIMARY KEY " ++ (← positionsSql table table.primaryKey table.autoIncrement) ++ conflictClause table.primaryKeyAlgorithm]
  let mut before := []
  let mut afterKeys := []
  for (key, index) in table.uniqueKeys.zipIdx do
    if !(key.length == 1 && key.head?.any table.inlineUnique.contains) then
      let term := "UNIQUE " ++ (← positionsSql table key) ++ conflictClause (uniqueAlgorithm table index)
      if index < table.uniqueBeforePrimary then before := term :: before else afterKeys := term :: afterKeys
  definitions := definitions ++ before.reverse ++ primary ++ afterKeys.reverse ++ (← table.checks.mapM (checkSql table))
  for key in table.foreignKeys do
    definitions := definitions ++ ["FOREIGN KEY " ++ (← positionsSql table key.columns) ++ " " ++ (← referencesSql key)]
  let options := (if table.withoutRowid then ["WITHOUT ROWID"] else []) ++ (if table.strict then ["STRICT"] else [])
  let quoted ← identifier name
  let create := "CREATE TABLE " ++ quoted ++ " (" ++ String.intercalate ", " definitions ++ ")" ++
    (if options.isEmpty then "" else " " ++ String.intercalate ", " options) ++ ";\n"
  if table.quotedRename then
    let column ← identifier (← table.columns.head?).name
    return create ++ "ALTER TABLE " ++ quoted ++ " RENAME COLUMN " ++ column ++ " TO " ++ column ++ ";\n"
  return create

/-- Propose a CREATE INDEX statement. Column positions of the key and WHERE expression
refer to the indexed table, even when other catalog objects precede it. -/
def indexSql (catalog : Catalog) (name : Identifier) (index : CatalogIndex) : Option String := do
  let entry ← catalog[index.table]?
  let .table owner := entry.entry | none
  let table := { owner with exactNames := index.exactNames }
  let keys ← index.keys.mapM fun key => do
    let term ← match key.term with
      | .column position => columnReferenceSql table position
      | .expression expr => resolvedExprSql table expr
    return term ++ " COLLATE " ++ key.collation.sqlName ++ (if key.descending then " DESC" else "")
  let filter ← index.filter.mapM (resolvedExprSql table)
  return (if index.unique then "CREATE UNIQUE INDEX " else "CREATE INDEX ") ++ (← identifier name) ++
    " ON " ++ (← identifier entry.name) ++ " (" ++ String.intercalate ", " keys ++ ")" ++
    (filter.map (" WHERE " ++ ·)).getD "" ++ ";\n"

/-! SQL reconstruction for computed catalogs. The replay checker runs the proposed construction
and compares its catalog, rowids and values with the witness. -/

/-- Insert one row using SQLite's generated rowid. The model does not support explicit
implicit-rowid INSERT columns, so exact reconstruction rejects nonsequential rowids.
Every cell uses the shared storage-preserving spelling, including NULL, BLOB and text.
An INTEGER PRIMARY KEY column gets its value, which is the rowid. -/
def rowSql (name : Identifier) (table : CatalogTable) (row : Row) : Option String := do
  guard (row.values.length == table.columns.length)
  let writable := (table.columns.zip row.values).filter fun pair => pair.1.generated.isNone
  let columns ← writable.mapM fun pair => identifier pair.1.name
  let values ← writable.mapM fun pair => valueLiteral pair.2
  let quoted ← identifier name
  return "INSERT INTO " ++ quoted ++ " (" ++ String.intercalate ", " columns ++ ") VALUES (" ++
    String.intercalate ", " values ++ ");\n"

/-- Use a short-lived table when the original creator of {lit}`sqlite_sequence` was dropped.
The helper name is longer than every catalog name, so it cannot hide another object. -/
private def createSequenceSql (catalog : Catalog) : String :=
  let width := catalog.foldl (fun n obj => max n obj.name.bytes.length) 0
  let name := String.ofList (List.replicate (width + 1) 'z')
  "CREATE TABLE " ++ name ++ " (id INTEGER PRIMARY KEY AUTOINCREMENT);\nDROP TABLE " ++ name ++ ";\n"

/-- Reconstruct marks with ordinary inserts where possible. Loading the live rows makes
one sequence entry per populated automatic table, in catalog order. A deleted high id
can be replayed by inserting and deleting it again before the witness starts. -/
private def sequenceHistory (database : Database) (rows : List Row) : Option (List String) := do
  let catalog := database.raw.catalog
  let mut pending := catalog.zipIdx.filterMap fun (obj, i) => do
    let .table t := obj.entry | none
    guard (t.autoIncrement && !(database.raw.rows.getD i []).isEmpty)
    return obj.name.bytes
  let mut seen := []
  let mut fragments := []
  for (row, i) in rows.zipIdx do
    let [.text bytes, .integer mark] := row.values | none
    guard (row.rowid == Int.ofNat (i + 1) && mark >= 0 && !seen.contains bytes)
    seen := bytes :: seen
    let name := Identifier.ofBytes bytes
    let (position, table) ← catalog.findTable name
    guard (table.autoIncrement && (← catalog[position]?).name == name)
    let live := database.raw.rows.getD position []
    if live.isEmpty then guard pending.isEmpty
    else
      guard (pending.head? == some bytes)
      pending := pending.tail
      let highest := live.foldl (fun n r => max n r.rowid) (0 : Int)
      guard (mark >= highest)
      if mark == highest then continue
    guard (!catalog.any (·.isTrigger) && table.allForeignKeys.isEmpty)
    let key ← identifier (← table.columns[← table.rowidAlias]?).name
    let target ← identifier name
    let id ← valueLiteral (.integer mark)
    fragments := ("INSERT OR IGNORE INTO " ++ target ++ " (" ++ key ++ ") VALUES (" ++ id ++ ");\n") :: fragments
    fragments := ("DELETE FROM " ++ target ++ " WHERE " ++ key ++ " = " ++ id ++ ";\n") :: fragments
  guard pending.isEmpty
  return fragments.reverse

/-- After loading the user data, reproduce the sequence entries. When ordinary inserts
cannot recover the history, emit native SQL with the original rowids and cells. The
model checker declines a construction if it cannot validate these writes. -/
def sequenceSqlWith [Monad m] (check : String → m Unit) (database : Database) : m (Option String) := do
  let some (position, _) := database.raw.catalog.findTable Catalog.sequenceName | return some ""
  let rows := database.raw.rows.getD position []
  if let some fragments := sequenceHistory database rows then
    for sql in fragments do
      check sql
    return some (String.join fragments)
  let clear := "DELETE FROM sqlite_sequence;\n"
  check clear
  let mut fragments := [clear]
  for row in rows do
    check ""
    let some values := (.integer row.rowid :: row.values).mapM valueLiteral | return none
    let sql := "INSERT INTO sqlite_sequence(rowid,name,seq) VALUES (" ++ String.intercalate ", " values ++ ");\n"
    check sql
    fragments := sql :: fragments
  return some (String.join fragments.reverse)

/-- Propose a SQL construction from the catalog. Visit catalog entries in order and insert
each user table's rows after creation. SQLite creates the sequence table implicitly. Restore
its contents last. The replay consumer checks the construction before it uses the SQL. -/
def databaseSqlWith [Monad m] (check : String → m Unit) (database : Database) : m (Option String) := do
  let mut fragments := []
  let mut sequenceCreated := false
  for (object, position) in database.raw.catalog.zipIdx do
    check ""
    if let .table table := object.entry then
      if object.name == Catalog.sequenceName then
        unless sequenceCreated do
          let sql := createSequenceSql database.raw.catalog
          check sql
          fragments := sql :: fragments
        continue
      sequenceCreated := sequenceCreated || table.autoIncrement
    let create := match object.entry with
      | .table table => tableSql object.name table
      | .index idx => indexSql database.raw.catalog object.name idx
      | .view view => viewSql object.name view
      | .trigger trigger => triggerSql object.name trigger
    let some sql := create | return none
    check sql
    fragments := sql :: fragments
    if let .table table := object.entry then
      for row in database.raw.rows.getD position [] do
        check ""
        let some insert := rowSql object.name table row | return none
        check insert
        fragments := insert :: fragments
  let some sequence ← sequenceSqlWith check database | return none
  return some (String.join (sequence :: fragments).reverse)

/-- Propose SQL for a computed database. The empty database gives empty text. A stored value
that has no SQL spelling gives none. Exact replay checks the proposed construction. -/
def databaseSql (database : Database) : Option String :=
  Id.run (databaseSqlWith (fun _ => pure ()) database)

end Belay.Sqlite.Replay
