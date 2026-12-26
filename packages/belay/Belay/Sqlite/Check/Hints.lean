import Belay.Sqlite.Check.Databases

set_option doc.verso true

/-! Expression hints for small SQL samples. The traversal reuses the model's literal reader
and proposes column names and values without making assumptions about the database. -/

namespace Belay.Sqlite.Sampling

open Belay.Sqlite.Model

/-- Names and values that suggest small candidate schemas and rows. A qualified column
keeps its source name; an unqualified column has none. These are search hints, not facts
about the database or evidence for a claim. Use an empty record when no SQL is available. -/
structure Hints where
  /-- Column references in source order, with an optional table or alias qualifier. -/
  columns : List (Option Identifier × Identifier) := []
  /-- Literal values in source order, interpreted by the model's existing literal reader. -/
  values : List Value := []

/-- Combine hints in source order; schema construction can then remove duplicate names. -/
def Hints.append (first second : Hints) : Hints :=
  { columns := first.columns ++ second.columns, values := first.values ++ second.values }

/-- Read a literal through the model. An expression outside that reader's domain adds no
value hint; this refusal has no effect on the meaning of the original SQL. -/
private def literalHint (expression : Syntax.Expr) : Hints :=
  { values := (literalDefault expression).toOption.toList }

mutual
/-- Collect column names and literal values from an SQL expression. Subquery bodies are
collected separately from the statement's indexed subquery list. Parameters contribute
through their bound values, rather than through their numeric slot indexes. -/
def expressionHints : Syntax.Expr → Hints
  | expression@(.null) | expression@(.numeric _) | expression@(.string _) | expression@(.blob _) =>
    literalHint expression
  | .identifier name quote =>
    if quote == .none && (name.isKeyword (bytes! "true") || name.isKeyword (bytes! "false")) then
      literalHint (.identifier name quote)
    else { columns := [(none, name)] }
  | .qualified source column _ => { columns := [(some source, column)] }
  | expression@(.negate operand) | expression@(.positive operand) =>
    (literalHint expression).append (expressionHints operand)
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right
  | .concatenate left right => (expressionHints left).append (expressionHints right)
  | .not operand | .isNull operand _ | .cast operand _ | .collate operand _
  | .inQuery operand .. => expressionHints operand
  | .call _ arguments | .caseOf arguments _ => expressionListHints arguments
  | .inList operand values _ => (expressionHints operand).append (expressionListHints values)
  | .between operand low high _ =>
    ((expressionHints operand).append (expressionHints low)).append (expressionHints high)
  | .raise _ (some message) => expressionHints message
  | .raise _ none => {}
  | .parameter _ | .currentTime _ | .callStar _ | .exists _ | .subquery _ => {}
termination_by expression => sizeOf expression

/-- Combine expression hints in list order, using the same traversal for every clause. -/
def expressionListHints : List Syntax.Expr → Hints
  | [] => {}
  | first :: rest => (expressionHints first).append (expressionListHints rest)
termination_by expressions => sizeOf expressions
end

/-- Hints from explicit result expressions. Stars add no column names because their width
is a property of the database, which the checker is trying to discover. -/
def resultHints (columns : List Syntax.ResultColumn) : Hints :=
  columns.foldl (fun hints column => match column with
    | .expression expression _ _ => hints.append (expressionHints expression)
    | .star | .sourceStar _ => hints) {}

/-! Candidate schemas from query clauses. Keeping this heuristic separate from
certification lets callers replace it with explicit schemas or arbitrary generators. -/

/-- Search hints for one or more SQL statements. Named sources suggest physical tables;
expressions suggest their columns and row values. Explicit schemas remain available when
SQL alone cannot identify a database, for example a view or a table's declared constraints. -/
structure SchemaHints where
  /-- Named table references, retaining aliases for qualified column hints. -/
  sources : List Syntax.TableReference := []
  /-- Columns and literals from the query clauses. -/
  expressions : Hints := {}

/-- Keep hints in their SQL traversal order. This order makes repeated seeded searches
reproducible and can be replaced by a caller's explicit candidate sequence. -/
def SchemaHints.append (first second : SchemaHints) : SchemaHints :=
  { sources := first.sources ++ second.sources
    expressions := first.expressions.append second.expressions }

/-- Collect a SELECT's clauses, including join conditions and USING columns. Derived sources
and table-valued functions contribute expressions, but do not invent a physical table with
the function or subquery's name. Indexed subqueries are collected separately. -/
def queryHints (columns : List Syntax.ResultColumn) (source : Option Syntax.TableReference)
    (joins : List Syntax.Join) (filter : Option Syntax.Expr) (groupBy : List Syntax.Expr)
    (orderBy : List Syntax.OrderTerm) (limit offset having : Option Syntax.Expr) : SchemaHints :=
  let references := source.toList ++ joins.map (·.source)
  let clauses := filter.toList ++ groupBy ++ orderBy.map (·.expression) ++ limit.toList ++
    offset.toList ++ having.toList ++ joins.flatMap (·.condition.toList) ++
    references.flatMap (fun reference => reference.arguments.getD [])
  let usingColumns := joins.flatMap fun join =>
    (join.usingColumns.getD []).map fun name => (none, name)
  { sources := references.filter fun reference => reference.query.isNone && reference.arguments.isNone
    expressions := ((resultHints columns).append (expressionListHints clauses)).append
      { columns := usingColumns } }

/-- Collect one indexed subquery through the same clause traversal as a top-level SELECT. -/
def subqueryHints (query : Syntax.Subquery) : SchemaHints :=
  queryHints query.columns query.source query.joins query.filter query.groupBy query.orderBy
    query.limit query.offset query.having

/-- Nullable, unconstrained schema candidates suggested by named sources and column reads.
Unqualified columns are offered on each named source; qualified columns match its table or
alias. A star-only table gets column {lit}`a`. These are finite guesses, never assumptions;
the original claim and any precondition must still be certified at a selected database. -/
def SchemaHints.schema (hints : SchemaHints) : Option Database :=
  let tableNames := hints.sources.foldl (fun names source =>
    if names.any (·.sameName source.table) then names else names ++ [source.table]) []
  let tables := tableNames.map fun table =>
    let references := hints.sources.filter (·.table.sameName table)
    let names := hints.expressions.columns.filterMap fun (qualifier, column) =>
      if qualifier.all (fun name => references.any fun reference =>
        reference.table.sameName name || reference.alias.any (·.sameName name)) then some column else none
    let names := names.foldl (fun names name =>
      if names.any (·.sameName name) then names else names ++ [name]) []
    (table.text, (if names.isEmpty then [Identifier.ofString "a"] else names).map Identifier.text)
  Sampling.schema tables

/-! SQL-guided candidates for the shared sampler. Statement names and bound values seed
the same database and value generators used by explicit-schema and Plausible callers. -/

/-- Hints for a write target and its expressions. Named write columns suggest columns even
when they do not occur in an expression, as in an INSERT column list. Keep the alias so
that a reference such as {lit}`x.id` in {lit}`DELETE FROM t AS x WHERE x.id=1` suggests a
column of {lit}`t`. -/
private def writeHints (table : Identifier) (columns : List Identifier)
    (expressions : List Syntax.Expr) (returning : List Syntax.ResultColumn)
    (subqueries : List Syntax.Subquery) (alias : Option Identifier := none) : SchemaHints :=
  let current : SchemaHints :=
    { sources := [{ table, alias }]
      expressions := ((expressionListHints expressions).append (resultHints returning)).append
        { columns := columns.map (fun column => (some table, column)) } }
  subqueries.foldl (fun hints query => hints.append (subqueryHints query)) current

/-- Hints from ON CONFLICT updates, including their target columns, assigned values and
filters. They remain candidate suggestions; the checker never assumes a conflict occurs. -/
private def conflictHints (conflicts : List Syntax.ConflictClause) : Hints :=
  conflicts.foldl (fun hints clause =>
    let target : Hints := { columns := (clause.target.getD []).map (none, ·) }
    let action : Hints := match clause.action with
      | .nothing => {}
      | .update assignments filter =>
        (expressionListHints (assignments.map (·.2) ++ filter.toList)).append
          { columns := assignments.map fun (name, _) => (none, name) }
    (hints.append target).append action) {}

/-- Infer candidate names and constants from query clauses and write targets.
CREATE TABLE AS SELECT suggests the source tables. Creating the target in the
candidate could suppress evaluation of the query. Other table and trigger DDL,
DROP INDEX, transaction control and PRAGMAs add no guesses; explicit schema inputs cover cases whose
constraints, views or ambient state cannot be inferred from SQL alone. -/
def statementHints : Syntax.Statement → SchemaHints
  | .createTableAs _ (some query) subqueries .. =>
    subqueries.foldl (fun hints nested => hints.append (subqueryHints nested)) (subqueryHints query)
  | .createTableAs _ none .. => {}
  | .select columns source joins filter groupBy orderBy limit offset subqueries having _ _ =>
    subqueries.foldl (fun hints query => hints.append (subqueryHints query))
      (queryHints columns source joins filter groupBy orderBy limit offset having)
  | .insert table columns rows conflicts _ returning subqueries .. =>
    let hints := writeHints table (columns.getD []) rows.flatten returning subqueries
    { hints with expressions := hints.expressions.append (conflictHints conflicts) }
  | .insertSelect table columns body conflicts _ returning .. =>
    let written := writeHints table (columns.getD []) [] returning []
    let query := body.subqueries.foldl (fun hints query => hints.append (subqueryHints query))
      (queryHints body.columns body.source body.joins body.filter body.groupBy body.orderBy body.limit body.offset
        body.having)
    let hints := written.append query
    { hints with expressions := hints.expressions.append (conflictHints conflicts) }
  | .update table assignments filter returning subqueries alias .. =>
    writeHints table (assignments.map (·.1)) (assignments.map (·.2) ++ filter.toList) returning subqueries alias
  | .delete table filter returning subqueries alias .. => writeHints table [] filter.toList returning subqueries alias
  | .createIndex _ _ table terms filter _ .. =>
    writeHints table [] (terms.map (·.expression) ++ filter.toList) [] []
  | .createTable .. | .createView .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView .. | .dropIndex .. | .begin _ | .commit | .rollback
  | .pragma .. | .createTrigger .. | .dropTrigger .. => {}

/-- Infer names and literal/bound values from each script statement in order. Bindings are
included as actual values, so a parameterized query uses the same targeted row candidates
as its literal counterpart. Use these hints with an explicit schema to preserve constraints. -/
def scriptHints (script : Script) : SchemaHints :=
  script.statements.foldl (fun hints (statement, values) =>
    let found := statementHints statement
    hints.append { found with expressions := found.expressions.append { values } }) {}

/-- The empty database, then targeted databases under the inferred schema, in stable order.
Schema inference is a bounded heuristic: it supplies no assumption to the original claim.
Use {name}`targeted` with an explicit database or a custom sequence when SQL has insufficient
schema information. Duplicate candidates are harmless and keep source order transparent. -/
def scriptCandidates (script : Script) : List Database :=
  let hints := scriptHints script
  Database.empty :: (hints.schema.toList.flatMap fun base => targeted base hints.expressions.values)

/-! The touched tables of a claim: the tables that its statements read or write, and the tables
that SQLite reads or writes for them through triggers, views and foreign keys. The search fills
only these tables, so that a large schema does not multiply its candidates. The result is a
choice of candidates only: certification decides every result. -/

/-- The tables and views that a statement reads or writes, by name: the named sources of its
queries and subqueries and its write target, or the table of CREATE INDEX, which reads its rows
({name}`statementHints`). For CREATE TABLE AS SELECT, include the source tables
when the query is available. Transaction control names
none. None for every other statement, for example ALTER TABLE, CREATE TRIGGER or a PRAGMA,
whose tables the hints do not name: then every table counts as touched. -/
def statementTables (statement : Syntax.Statement) : Option (List Identifier) :=
  match statement with
  | .createTableAs _ none .. => none
  | .createTableAs _ (some _) .. | .select .. | .insert .. | .insertSelect .. | .update .. | .delete .. | .createIndex .. =>
    some ((statementHints statement).sources.map (·.table))
  | .begin _ | .commit | .rollback => some []
  | .createTable .. | .createView .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn ..
  | .dropTable .. | .dropView .. | .dropIndex .. | .pragma .. | .createTrigger .. | .dropTrigger .. => none

/-- The names of the tables and views that a list of statements reads or writes
({name}`statementTables`), or none when one of them does not name its tables. -/
def statementsTables (statements : List Syntax.Statement) : Option (List Identifier) :=
  statements.foldlM (fun names statement => (names ++ ·) <$> statementTables statement) []

/-- The foreign keys of a table: those of its columns, then those of the table. -/
def allForeignKeys (table : CatalogTable) : List ForeignKey :=
  table.columns.flatMap (·.foreignKeys) ++ table.foreignKeys

/-- The names that one catalog object adds to a set of touched names, or none when it makes
every table touched:
- a touched table adds the parents of its foreign keys;
- a table with a foreign key to a touched table is added, because the actions and checks of
  the key run when the parent changes;
- a trigger on a touched table adds the tables of its body ({name}`statementsTables`);
- a touched view adds the tables of its query and subqueries. -/
def objectTables (touched : List Identifier) (object : CatalogObject) : Option (List Identifier) :=
  let isTouched (name : Identifier) := touched.any (·.sameName name)
  match object.entry with
  | .table table =>
    let parents := (allForeignKeys table).map (·.table)
    if isTouched object.name then some parents
    else if parents.any isTouched then some [object.name]
    else some []
  | .trigger trigger =>
    if isTouched trigger.table then statementsTables (trigger.body.map (·.statement)) else some []
  | .view view =>
    if isTouched object.name then
      some ((view.query :: view.subqueries).flatMap fun query => (subqueryHints query).sources.map (·.table))
    else some []
  | .index _ => some []

/-- The touched names of a catalog: the given names, closed under {name}`objectTables`, or none
when every table counts as touched. Each round adds a name of the catalog or stops, so the
fuel of one round per object and one more suffices. -/
def touchedNames (catalog : Catalog) (names : List Identifier) : Option (List Identifier) :=
  go (catalog.length + 1) names
where
  /-- One round of the closure, with the remaining fuel. -/
  go : Nat → List Identifier → Option (List Identifier)
    | 0, _ => none
    | fuel + 1, names => do
      let added ← catalog.foldlM (fun found object => (found ++ ·) <$> objectTables names object) []
      let named := added.filter fun name =>
        !names.any (·.sameName name) && catalog.any (·.name.sameName name)
      if named.isEmpty then return names
      go fuel (names ++ named.eraseDups)

/-- Whether the search fills a catalog object: a table among the touched names. With none,
every table. -/
def fills (touched : Option (List Identifier)) (object : CatalogObject) : Bool :=
  match object.entry with
  | .table _ => touched.all fun names => names.any (·.sameName object.name)
  | .index _ | .trigger _ | .view _ => false

/-- The database without the rows of the tables that the search does not fill ({name}`fills`). -/
def onlyTouched (touched : Option (List Identifier)) (raw : Database.Raw) : Database.Raw :=
  { raw with rows := raw.catalog.zipIdx.map fun (object, position) =>
      if fills touched object then raw.rows.getD position [] else [] }

end Belay.Sqlite.Sampling
