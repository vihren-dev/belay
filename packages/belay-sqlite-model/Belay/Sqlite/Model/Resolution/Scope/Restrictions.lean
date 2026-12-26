module

public section

set_option doc.verso true

/-! The registry of model restrictions: SQL that SQLite accepts but the model does not describe. Resolution
refuses it, and the user reads its message. Each restriction is one constructor of {lit}`RestrictionKind`,
which names the decision that introduced it. Its id and message are in {lit}`Belay.Sqlite.Model.RestrictionText`;
{lit}`docs/semantic-subset.md` lists every id. -/

namespace Belay.Sqlite.Model

/-- A model restriction of name resolution. The comment of each constructor says what
the model does not describe and which decision introduced the restriction. -/
inductive RestrictionKind where
  /-- A schema contains only CREATE TABLE, CREATE VIEW, CREATE INDEX and CREATE TRIGGER statements (ADR 0008; ADR 0018, D5). -/
  | schemaStatement
  /-- CREATE TABLE AS SELECT with an unsupported source or result column. -/
  | materialization
  /-- The requested internal table definition is outside the model. SQLite creates the sequence table implicitly. -/
  | engineTable
  /-- Column names {lit}`rowid`, {lit}`_rowid_` and {lit}`oid` are not modeled (ADR 0008). -/
  | rowidColumnName
  /-- The requested default lies outside the supported literals and scalar expressions (ADR 0008, T14). -/
  | unmodeledDefault
  /-- A string literal or a double-quoted non-column name as a key term of CREATE INDEX: SQLite reads a string that names a column as that column (ADR 0014, slice 1). -/
  | indexStringTerm
  /-- A date and time function in a key term or the filter of CREATE INDEX: SQLite refuses one that reads the clock only when it writes a row (ADR 0014, slice 1). -/
  | indexDateFunction
  /-- A JSON function in a key term or the filter of CREATE INDEX: it can fail while a row is written, which the model's key check does not describe (ADR 0014, slice 1). -/
  | indexJsonFunction
  /-- A {lit}`COLLATE` in an expression with a name that names no collation: SQLite looks the name up only where it
  uses the collation, and its query planner decides some of those uses, so the model cannot tell whether the statement
  fails (ADR 0014, slice 3). -/
  | unknownCollation
  /-- A time keyword, a date and time function, a call of {lit}`changes()`, {lit}`total_changes()` or
  {lit}`last_insert_rowid()`, or a JSON function in a CHECK constraint: the first three can give another value on each
  evaluation, and the last can fail while a row is written (ADR 0014, slice 4; ADR 0024, D2). -/
  | checkFunction
  /-- A CHECK of ADD COLUMN that SQLite cannot resolve: SQLite reports it while the statement runs, as
  {lit}`error in table %s after add column: %s`, which the model does not describe (ADR 0014, slice 4). -/
  | addColumnCheckError
  /-- A date and time function or a JSON function in a generated column: SQLite refuses {lit}`'now'` only when it
  writes a row, and a JSON function can fail while a row is written (ADR 0014, slice 5). -/
  | generatedFunction
  /-- Generated columns that read each other in a loop: SQLite reports it while CREATE TABLE runs. -/
  | generatedLoop
  /-- A parameter where SQLite prohibits one, in an expression where SQLite's walk of names can also find another
  error: which error SQLite reports depends on the walk (ADR 0019, D1). -/
  | parameterErrorOrder
  /-- A {lit}`DO UPDATE` that assigns a generated column: SQLite refuses it only when a row conflicts. -/
  | upsertGenerated
  /-- ADD COLUMN to a {lit}`STRICT` table with a type that it does not admit, or with a default that does not fit the
  type: SQLite reports it while the statement runs, which the model does not describe (ADR 0014, slice 6). -/
  | addColumnStrictType
  /-- DROP INDEX of a name that begins with {lit}`sqlite_autoindex_` and is no catalog index: the catalog does not name
  the indexes of UNIQUE and PRIMARY KEY constraints, which SQLite refuses to drop (ADR 0014, slice 7). -/
  | dropConstraintIndex
  /-- The added column requires unmodeled default evaluation. -/
  | addColumnConstraint
  /-- A {lit}`SET` value that reads the row is not modeled for a column of a unique key (ADR 0012, amendment 1, owner decision 1). -/
  | rowDependentKey
  /-- {lit}`ON CONFLICT DO UPDATE` without a target on a table with more than one key: SQLite then chooses the key of
  the conflict by its internal order of indexes. -/
  | conflictWithoutTarget
  /-- Keys of one INSERT with different conflict algorithms other than REPLACE: SQLite's internal order of keys decides
  which one applies to a row that conflicts on both. -/
  | mixedConflictAlgorithms
  /-- UPDATE of a table with a constraint algorithm other than ABORT: {lit}`UPDATE OR` and the algorithms of UPDATE are
  not modeled (ADR 0012, amendment 4). -/
  | constraintAlgorithmUpdate
  /-- REPLACE of a NOT NULL column with a default: REPLACE stores the default for a NULL, which the model does not evaluate. -/
  | replaceDefault
  /-- A column named twice in INSERT is not modeled (ADR 0008). -/
  | insertColumnTwice
  /-- A column assigned twice in UPDATE is not modeled (ADR 0008). -/
  | updateColumnTwice
  /-- A rowid name ({lit}`rowid`, {lit}`_rowid_` or {lit}`oid`) that is not a column is not modeled in an expression
  (ADR 0012 slice 3a; extended 2026-10-14), where SQLite reads the rowid and the model would report
  {lit}`no such column`. As the column of a {lit}`SET` assignment it assigns the rowid alias; for a table without one
  it is this restriction, since a resolved write cannot assign the physical rowid (2026-10-21); so does a rowid name in an INSERT column list. -/
  | rowidName
  /-- A join operator that SQLite refuses with {lit}`unknown join type`, such as {lit}`INNER OUTER JOIN`, is not
  modeled: the model has no such prepare error (ADR 0012, amendment 2; ADR 0013, amendment 2). -/
  | joinOperator
  /-- An {lit}`ON` condition that names a source joined after it is not modeled: SQLite moves it to {lit}`WHERE` for a
  {lit}`FROM` without outer joins and refuses it otherwise, with a prepare error that the model does not have (ADR
  0012, amendment 2; ADR 0013, amendment 2). -/
  | laterTableInOn
  /-- An unsupported access to an internal SQLite table, such as a write to {lit}`sqlite_sequence`. -/
  | systemTable
  /-- A function of the pinned library that the model does not describe, or a form of it that it does not describe,
  such as a window function (ADR 0012 slices 1, 2, 6b and 6c; ADR 0015). -/
  | unmodeledFunction
  /-- An aggregate where the model does not describe it, such as the argument of a call that can fail, whose faults
  the model's scan reads without the aggregate's value (ADR 0012 slice 1; ADR 0018, slice 3). -/
  | aggregateInExpression
  /-- A result column alias inside WHERE or an ORDER BY expression is not modeled (ADR 0012 slice 1). -/
  | aliasInExpression
  /-- A view body error that SQLite finds only when a statement runs the view, or that the model cannot place before (ADR 0017). -/
  | viewBodyCheck
  /-- Only a column name or a result column number is modeled in GROUP BY (ADR 0012 slice 1). -/
  | groupByTerm
  /-- A result column outside GROUP BY in an aggregate query is not modeled (ADR 0012 slice 1). -/
  | bareColumn
  /-- An {lit}`ORDER BY` term of an aggregate query that reads a column outside the grouping terms is not modeled (ADR
  0012 slice 1; ADR 0018, slice 3). -/
  | aggregateOrderBy
  /-- Only an integer literal is modeled as LIMIT or OFFSET (ADR 0012 slice 1). -/
  | windowValue
  /-- A negative literal OFFSET is not modeled (ADR 0012 slice 1); a negative bound OFFSET is 0. -/
  | negativeOffset
  /-- SUM in a grouped query with LIMIT or OFFSET is not modeled, because SQLite may stop before an overflowing group
  (ADR 0012 slice 2). -/
  | windowedGroupSum
  /-- A constant value in {lit}`VALUES` or {lit}`SET` whose JSON function fails is not modeled, because the model does
  not describe when SQLite evaluates it (ADR 0012 slice 6b). -/
  | constantFunctionError
  /-- Only {lit}`json_each` with one or two arguments, and two pragmas with one text literal and no name of {lit}`arg`
  or {lit}`schema`, are modeled in {lit}`FROM` (ADR 0012 slice 6d; ADR 0019, D2). -/
  | tableFunction
  /-- A table-valued function as the right operand of a right or full join, or with {lit}`NATURAL` or {lit}`USING`, and
  a {lit}`NATURAL` join after one, are not modeled: a correlated source has no fixed rows to keep unmatched, and
  {lit}`NATURAL` skips hidden columns (ADR 0012 slice 6d; ADR 0013, amendment 2). -/
  | functionJoin
  /-- An argument of {lit}`json_each` that reads a later source is not modeled: SQLite evaluates it only because its
  planner reorders inner joins, and the model joins in written order (ADR 0012 slice 6d; ADR 0013, amendment 2). -/
  | laterSourceInArguments
  /-- An argument of a JSON function that reads it as SQL value, such as a value of {lit}`json_array` or the operand of
  {lit}`json_group_array`, is not modeled when it passes on a JSON call through {lit}`COALESCE`, {lit}`iif`,
  {lit}`nullif`, {lit}`min` or {lit}`max`: SQLite keeps the JSON subtype through such expressions, which the model does
  not describe (ADR 0015, slice 3). -/
  | jsonSubtype
  /-- A subquery outside the expressions of a {lit}`SELECT` that the model resolves, such as in an {lit}`ON` condition or an unexpanded catalog view,
  a {lit}`json_each` argument or another statement, is not modeled (ADR 0018, slice 1). -/
  | subqueryHere
  /-- An aggregate in a subquery whose argument reads a cell of a query around it is not modeled: SQLite computes an
  aggregate whose argument reads only outer columns in the outer query (checked natively:
  {lit}`SELECT (SELECT count(t.k) FROM u) FROM t` gives one row) (ADR 0018, slice 1). -/
  | outerAggregate
  /-- A query without {lit}`FROM` that has both a subquery and a call that can fail is not modeled: the model reports a
  certain failure that the value of the subquery of SQLite's plan could avoid (ADR 0018, slice 1). -/
  | subqueryFallibleCall
  /-- A self-read outside the stable UPDATE forms is restricted. SQLite can evaluate an uncorrelated subquery
  once, but a correlated one over the rows that the statement has already changed, in the order in which it writes them
  (ADR 0018, slice 1). -/
  | subqueryReadsTarget
  /-- An {lit}`ORDER BY` expression of {lit}`SELECT DISTINCT` that is no result column is not modeled: SQLite sorts
  each kept row by the value of a row that its plan chooses (ADR 0018, slice 3). -/
  | distinctOrderBy
  /-- With foreign keys on, a write that processes a foreign key that is {lit}`DEFERRABLE INITIALLY DEFERRED` is not
  modeled: SQLite counts its violations across the statements of the transaction and checks the count at {lit}`COMMIT`
  (ADR 0018, slice 4). -/
  | deferredForeignKey
  /-- With foreign keys on, an INSERT with {lit}`ON CONFLICT DO UPDATE` whose table has a foreign key to check is not
  modeled: SQLite checks the keys of the updated row as an UPDATE does (ADR 0018, slice 4). -/
  | foreignKeyUpsert
  /-- {lit}`RAISE` in a trigger outside the one result column of a SELECT without {lit}`FROM`, where it is the column
  or a result of its {lit}`CASE`, and a {lit}`RAISE` whose message can fail, are not modeled: the model evaluates
  {lit}`RAISE` only where SQLite certainly reaches it in a known order (ADR 0018, slice 5). -/
  | raiseForm
  /-- A trigger form that the model does not describe: {lit}`ON CONFLICT DO UPDATE` in its body, a write of its body or
  a {lit}`WHEN` condition with a call that can fail, a {lit}`WHEN` condition with a subquery, triggers that fire each
  other past the bound of the resolution, and {lit}`ON CONFLICT DO UPDATE` on a table with a trigger, whose UPDATE
  triggers the resolution does not follow, and a call of {lit}`changes()`, {lit}`total_changes()` or
  {lit}`last_insert_rowid()` in a trigger program, in its body or its {lit}`WHEN` condition (ADR 0018, slice 5; ADR
  0024, D2). -/
  | triggerForm
  /-- A {lit}`BEFORE UPDATE` or {lit}`BEFORE DELETE` trigger whose program writes the table of its own event, directly
  or through the triggers and foreign-key actions that it fires, is not modeled: SQLite documents the result of the
  update or delete as undefined (ADR 0018, slice 5). -/
  | triggerWritesOwnTable
  /-- Two triggers of one table, time and event in the starting schema are not modeled: the case record lists the
  schema in name order, so it does not say which trigger SQLite created last and runs first (ADR 0018, slice 5). -/
  | schemaTriggerOrder
  /-- An {lit}`ORDER BY` term of a compound {lit}`SELECT` that the model cannot match with a result column as SQLite
  does is not modeled: an aggregate, an expression that is a result expression of a term after resolution but not as
  written, or a {lit}`COLLATE` term after which SQLite gives a result column a random name (ADR 0019, D3). -/
  | compoundOrderByTerm
  /-- A derived source whose duplicate output names need SQLite's random suffix is not modeled; give distinct aliases (ADR 0019, D5). -/
  | sourceColumnName
  /-- A valid recursive CTE, including recursion without the RECURSIVE keyword.
  Ordinary nonrecursive definitions use the normal query-source evaluator. -/
  | recursiveCommonTable
  /-- {lit}`PRAGMA foreign_key_check` without a table name when two or more tables have a mismatch: SQLite reports the
  first one in the order of its schema hash table (ADR 0019, D2). -/
  | foreignKeyMismatchOrder
  /-- {lit}`last_insert_rowid()` in an INSERT, an INSERT from a query or an upsert, and {lit}`total_changes()` in a write that runs trigger programs or foreign-key actions: these writes change the counter while they run (ADR 0024, D2). -/
  | connectionCounterRead
  /-- A call of {lit}`changes()`, {lit}`total_changes()`, {lit}`last_insert_rowid()`, {lit}`random()` or {lit}`randomblob(n)` in a generated column, an index expression or the filter of a partial index, in an expression with another error: the error that SQLite reports depends on the order of its walk (ADR 0024, D5). -/
  | nondeterministicErrorOrder
  /-- The schema {lit}`before` outside a two-state query or on a function source (ADR 0017, S6). -/
  | initialDatabase
  /-- A current schema qualifier in single-image resolution. Supply both images to a schema observation. -/
  | currentSchema
  /-- ALTER TABLE RENAME that passes the checks of SQLite's prepare, in a catalog with a view, trigger or table whose names the model cannot rewrite exactly, or with a new name outside the model (ADR 0019, D4). -/
  | alterRename
  /-- ALTER TABLE DROP COLUMN (ADR 0019, D4); until its resolution lands, every such statement. -/
  | alterDrop
  deriving Repr, DecidableEq

/-! The three registries of model restrictions (ADR 0013, D4). A restriction is
*unsupported* when its SQL is not yet modeled, *undecided* when SQLite's answer depends on
an internal order that the model does not predict, and *unrepresented* when the resolved
form loses a fact that evaluation would need. The third registry is the model's own
limitation and should shrink. -/

/-- The registry of a model restriction. Use {lean}`RestrictionRegistry.unsupported` for SQL
that is not yet modeled. -/
inductive RestrictionRegistry where
  /-- SQL that the model does not describe yet. -/
  | unsupported
  /-- SQL whose result depends on an internal order of SQLite, such as the order of its
  indexes or of the rows it reads, which the model does not predict. -/
  | undecided
  /-- SQL that the resolved form cannot express: the evaluator could decide it, but the
  resolved statement loses a fact it needs. The reason is in the docstring of each such
  restriction. -/
  | unrepresented
  deriving Repr, DecidableEq

/-- The registry of each restriction kind. The *unrepresented* kinds and their reasons:
* {lit}`rowidName`: a resolved expression has no read of the physical rowid. -/
def RestrictionKind.registry : RestrictionKind → RestrictionRegistry
  | .rowDependentKey | .conflictWithoutTarget | .mixedConflictAlgorithms | .windowedGroupSum
  | .constantFunctionError | .unknownCollation | .upsertGenerated | .subqueryFallibleCall
  | .subqueryReadsTarget | .distinctOrderBy | .triggerWritesOwnTable | .schemaTriggerOrder
  | .foreignKeyMismatchOrder => .undecided
  | .rowidName => .unrepresented
  | .schemaStatement | .materialization | .engineTable | .rowidColumnName
  | .unmodeledDefault | .indexStringTerm | .indexDateFunction | .indexJsonFunction | .checkFunction
  | .addColumnCheckError | .generatedFunction | .generatedLoop | .parameterErrorOrder
  | .addColumnStrictType
  | .dropConstraintIndex | .addColumnConstraint | .constraintAlgorithmUpdate
  | .replaceDefault | .insertColumnTwice | .updateColumnTwice | .joinOperator | .systemTable
  | .unmodeledFunction | .aggregateInExpression | .aliasInExpression | .viewBodyCheck | .groupByTerm | .bareColumn
  | .aggregateOrderBy | .windowValue | .negativeOffset | .tableFunction | .laterTableInOn | .functionJoin
  | .laterSourceInArguments | .jsonSubtype | .subqueryHere | .outerAggregate | .deferredForeignKey
  | .recursiveCommonTable | .foreignKeyUpsert | .raiseForm | .triggerForm | .sourceColumnName | .compoundOrderByTerm | .connectionCounterRead | .nondeterministicErrorOrder | .initialDatabase | .currentSchema | .alterRename | .alterDrop => .unsupported

/-! The stable ids and the complete list of model restrictions in
{name}`Belay.Sqlite.Model.RestrictionKind`. An id names the restriction in reports and in
{lit}`docs/semantic-subset.md`; it does not change when the message changes. -/

/-- The stable id of a restriction: lowercase words joined by hyphens. -/
def RestrictionKind.id : RestrictionKind → String
  | .schemaStatement => "schema-statement"
  | .materialization => "materialization"
  | .engineTable => "engine-table"
  | .rowidColumnName => "rowid-column-name"
  | .unmodeledDefault => "unmodeled-default"
  | .indexStringTerm => "index-string-term"
  | .indexDateFunction => "index-date-function"
  | .indexJsonFunction => "index-json-function"
  | .unknownCollation => "unknown-collation"
  | .checkFunction => "check-function"
  | .addColumnCheckError => "add-column-check-error"
  | .generatedFunction => "generated-function"
  | .generatedLoop => "generated-loop"
  | .parameterErrorOrder => "parameter-error-order"
  | .upsertGenerated => "upsert-generated"
  | .addColumnStrictType => "add-column-strict-type"
  | .dropConstraintIndex => "drop-constraint-index"
  | .addColumnConstraint => "add-column-constraint"
  | .rowDependentKey => "row-dependent-key"
  | .conflictWithoutTarget => "conflict-without-target"
  | .mixedConflictAlgorithms => "mixed-conflict-algorithms"
  | .constraintAlgorithmUpdate => "constraint-algorithm-update"
  | .replaceDefault => "replace-default"
  | .insertColumnTwice => "insert-column-twice"
  | .updateColumnTwice => "update-column-twice"
  | .rowidName => "rowid-name"
  | .joinOperator => "join-operator"
  | .laterTableInOn => "later-table-in-on"
  | .systemTable => "system-table"
  | .unmodeledFunction => "unmodeled-function"
  | .aggregateInExpression => "aggregate-in-expression"
  | .aliasInExpression => "alias-in-expression"
  | .viewBodyCheck => "view-body-check"
  | .groupByTerm => "group-by-term"
  | .bareColumn => "bare-column"
  | .aggregateOrderBy => "aggregate-order-by"
  | .windowValue => "window-value"
  | .negativeOffset => "negative-offset"
  | .windowedGroupSum => "windowed-group-sum"
  | .constantFunctionError => "constant-function-error"
  | .tableFunction => "table-function"
  | .functionJoin => "function-join"
  | .laterSourceInArguments => "later-source-in-arguments"
  | .jsonSubtype => "json-subtype"
  | .subqueryHere => "subquery-here"
  | .outerAggregate => "outer-aggregate"
  | .subqueryFallibleCall => "subquery-fallible-call"
  | .subqueryReadsTarget => "subquery-reads-target"
  | .distinctOrderBy => "distinct-order-by"
  | .deferredForeignKey => "deferred-foreign-key"
  | .foreignKeyUpsert => "foreign-key-upsert"
  | .raiseForm => "raise-form"
  | .triggerForm => "trigger-form"
  | .triggerWritesOwnTable => "trigger-writes-own-table"
  | .schemaTriggerOrder => "schema-trigger-order"
  | .sourceColumnName => "source-column-name"
  | .recursiveCommonTable => "recursive-common-table"
  | .compoundOrderByTerm => "compound-order-by-term"
  | .foreignKeyMismatchOrder => "foreign-key-mismatch-order"
  | .connectionCounterRead => "connection-counter-read"
  | .nondeterministicErrorOrder => "nondeterministic-error-order"
  | .initialDatabase => "initial-database"
  | .currentSchema => "current-schema"
  | .alterRename => "alter-rename"
  | .alterDrop => "alter-drop"

/-- Every restriction, in the order of the registry. -/
def RestrictionKind.all : List RestrictionKind :=
  [.schemaStatement, .materialization, .engineTable, .rowidColumnName, .unmodeledDefault, .indexStringTerm, .indexDateFunction, .indexJsonFunction, .unknownCollation, .checkFunction, .addColumnCheckError, .generatedFunction, .generatedLoop, .parameterErrorOrder, .upsertGenerated, .addColumnStrictType, .dropConstraintIndex, .addColumnConstraint, .rowDependentKey, .conflictWithoutTarget, .mixedConflictAlgorithms, .constraintAlgorithmUpdate, .replaceDefault, .insertColumnTwice, .updateColumnTwice, .rowidName, .joinOperator, .laterTableInOn, .systemTable, .unmodeledFunction, .aggregateInExpression, .aliasInExpression, .viewBodyCheck, .groupByTerm, .bareColumn, .aggregateOrderBy, .windowValue, .negativeOffset, .windowedGroupSum, .constantFunctionError, .tableFunction, .functionJoin, .laterSourceInArguments, .jsonSubtype, .subqueryHere, .outerAggregate, .subqueryFallibleCall, .subqueryReadsTarget, .distinctOrderBy, .deferredForeignKey, .foreignKeyUpsert, .raiseForm, .triggerForm, .triggerWritesOwnTable, .schemaTriggerOrder,
    .sourceColumnName, .recursiveCommonTable, .compoundOrderByTerm, .foreignKeyMismatchOrder, .connectionCounterRead, .nondeterministicErrorOrder, .initialDatabase, .currentSchema, .alterRename, .alterDrop]

-- The ids are distinct.
#guard (RestrictionKind.all.map RestrictionKind.id).eraseDups.length == RestrictionKind.all.length

/-! These messages explain to SQL authors why the model cannot prepare a statement. -/

/-- The message of a restriction that users read: what the model does not describe,
and what to write instead. -/
def RestrictionKind.message : RestrictionKind → String
  | .schemaStatement => "a schema contains only CREATE TABLE, CREATE VIEW, CREATE INDEX and CREATE TRIGGER statements; move the other statement to the script"
  | .materialization => "cannot materialize this query; use a supported SELECT and give its columns distinct names"
  | .engineTable => "this internal table definition is not modeled; omit explicit sqlite_sequence declarations and allow at least two columns for AUTOINCREMENT"
  | .rowidColumnName => "column names rowid, _rowid_ and oid are not modeled; rename the column"
  | .unmodeledDefault => "default expression is not modeled; use a literal default"
  | .indexStringTerm => "a string literal as an index key is not modeled; name the column without quotes"
  | .indexDateFunction => "a date and time function in an index key or WHERE clause is not modeled; index the column instead"
  | .indexJsonFunction => "a JSON function or another function that can fail, such as abs, like or unistr, in an index key or WHERE clause is not modeled; index the column instead"
  | .unknownCollation => "COLLATE with a name other than BINARY, NOCASE or RTRIM in an expression is not modeled; use one of these collations"
  | .checkFunction => "a time keyword, a date and time function, changes(), total_changes() or last_insert_rowid(), a JSON function or another function that can fail, such as abs, like or unistr, in a CHECK constraint is not modeled; check the column values instead"
  | .addColumnCheckError => "a CHECK of ADD COLUMN that names no column of the table, or uses an aggregate, is not modeled; correct the CHECK"
  | .generatedFunction => "a date and time function, a JSON function or another function that can fail, such as abs, like or unistr, in a generated column is not modeled; compute the value in the write"
  | .generatedLoop => "generated columns that read each other in a loop are not modeled; SQLite refuses the table"
  | .parameterErrorOrder => "a parameter in a CHECK constraint, a generated column or an index, in an expression with a function call, a subquery, a qualified name, a name that does not resolve, an unknown collation, IN () or AND with a number, is not modeled; remove the parameter, which SQLite refuses there unless it removes the expression first"
  | .upsertGenerated => "DO UPDATE of a generated column is not modeled; assign the columns that it reads"
  | .addColumnStrictType => "ADD COLUMN to a STRICT table without one of its types, or with a default that does not fit the type, is not modeled; use INT, INTEGER, REAL, TEXT, BLOB or ANY and a default of that type"
  | .dropConstraintIndex => "DROP INDEX of a name that begins with sqlite_autoindex_ is not modeled; SQLite does not drop the index of a UNIQUE or PRIMARY KEY constraint"
  | .addColumnConstraint => "the default of the added column is not modeled; use a literal default or no default"
  | .rowDependentKey => "a SET value that reads the row is not modeled for a column of a unique key; assign a constant value"
  | .conflictWithoutTarget => "DO UPDATE without a conflict target is not modeled for a table with more than one key; name the target columns"
  | .mixedConflictAlgorithms => "keys with different conflict algorithms other than REPLACE are not modeled; use one algorithm, for example with INSERT OR"
  | .constraintAlgorithmUpdate => "UPDATE of a table with ON CONFLICT constraint algorithms is not modeled; remove the algorithms or use INSERT"
  | .replaceDefault => "REPLACE of a NOT NULL column with a default is not modeled; write the value instead of NULL"
  | .insertColumnTwice => "a column named twice in INSERT is not modeled; name each column once"
  | .updateColumnTwice => "a column assigned twice in UPDATE is not modeled; assign each column once"
  | .rowidName => "the rowid names rowid, _rowid_ and oid are not modeled in expressions over a table, as the SET column of a table without an INTEGER PRIMARY KEY, or in an INSERT column list; name the table's columns"
  | .joinOperator => "this join operator is refused by SQLite and not modeled; write JOIN, LEFT JOIN or a comma"
  | .laterTableInOn => "an ON condition that names a table joined after it is not modeled; move the condition to WHERE or to the later join"
  | .systemTable => "this operation on an internal SQLite table is not modeled; use an application table"
  | .unmodeledFunction => "this function, or this form of it, is not modeled; rewrite the expression without it"
  | .aggregateInExpression => "an aggregate here is not modeled, such as the argument of a function that can fail; use the aggregate as a whole result column"
  | .aliasInExpression => "a result column alias inside WHERE, ON, GROUP BY, HAVING or an ORDER BY expression is not modeled; write the column expression"
  | .viewBodyCheck => "a view whose body has an error that SQLite finds only when a statement runs it is not modeled for a statement that reads only its columns; repair the view or select from it"
  | .groupByTerm => "a subquery is not modeled in GROUP BY; group by an expression without a subquery"
  | .bareColumn => "a result column outside GROUP BY in an aggregate query is not modeled; group by it or aggregate it"
  | .aggregateOrderBy => "an ORDER BY term of an aggregate query that reads a column outside GROUP BY is not modeled; order by a grouping term, an aggregate or a result column"
  | .windowValue => "only an integer literal or a lone parameter is modeled as LIMIT or OFFSET; write an integer or ?"
  | .negativeOffset => "a negative literal OFFSET is not modeled; write OFFSET 0 or more, or bind the value to a parameter"
  | .windowedGroupSum => "SUM in a grouped query with LIMIT or OFFSET is not modeled, because SQLite may stop before an overflowing group; remove the window or the SUM"
  | .constantFunctionError => "a constant value in VALUES or SET whose function fails, such as malformed JSON or abs of the smallest integer, is not modeled; correct the arguments"
  | .tableFunction => "only json_each with one or two arguments, and pragma_table_info and pragma_foreign_key_list with one text literal and without a name of their hidden columns arg and schema, are modeled as table-valued functions in FROM; use one of them or a table"
  | .functionJoin => "a table-valued function as the right operand of RIGHT or FULL JOIN, with NATURAL or USING, or before a NATURAL JOIN, is not modeled; write JOIN or LEFT JOIN with ON"
  | .laterSourceInArguments => "an argument of json_each that reads a later source is not modeled; write the source before json_each"
  | .jsonSubtype => "a JSON value passed on through coalesce, iif, nullif, min or max is not modeled as a JSON function argument; pass the JSON call directly"
  | .subqueryHere => "a subquery is modeled only in a SELECT statement, outside ON conditions and json_each arguments; rewrite the statement without it"
  | .outerAggregate => "an aggregate in a subquery whose argument reads a column of an outer query is not modeled, because SQLite computes it in the outer query; aggregate only columns of the subquery's own tables"
  | .subqueryFallibleCall => "a SELECT without FROM that has both a subquery and a function that can fail is not modeled; select from a table or remove the function"
  | .subqueryReadsTarget => "the subquery reads the written table and the model cannot establish that the result stays the same during the write. Read the table in a separate statement"
  | .distinctOrderBy => "an ORDER BY expression of SELECT DISTINCT that is no result column is not modeled; order by a result column"
  | .deferredForeignKey => "with foreign keys on, a write that checks a DEFERRABLE INITIALLY DEFERRED foreign key is not modeled, because SQLite checks such keys at COMMIT; declare the key without INITIALLY DEFERRED"
  | .foreignKeyUpsert => "with foreign keys on, INSERT with ON CONFLICT DO UPDATE on a table with foreign keys to check is not modeled; write the UPDATE as a separate statement"
  | .raiseForm => "RAISE in a trigger is modeled only as the one result column of a SELECT without FROM, alone or as a result of CASE, with a message that cannot fail; write SELECT RAISE(...) WHERE condition or SELECT CASE WHEN condition THEN RAISE(...) END"
  | .triggerForm => "a trigger with ON CONFLICT DO UPDATE in its body, with a function that can fail in a write of its body, with changes(), total_changes() or last_insert_rowid() in its body or its WHEN condition, with a WHEN condition that has a function that can fail or a subquery, or with too many triggers that fire each other, and ON CONFLICT DO UPDATE on a table with a trigger, are not modeled; move the work into separate statements"
  | .triggerWritesOwnTable => "a BEFORE UPDATE or BEFORE DELETE trigger that writes its own table is not modeled, because SQLite documents the result as undefined; use an AFTER trigger"
  | .schemaTriggerOrder => "two triggers of one table, time and event in the starting schema are not modeled, because the schema does not say which one SQLite runs first; create them in the script"
  | .sourceColumnName => "SQLite names a duplicate source column at random; give the source columns distinct AS aliases"
  | .recursiveCommonTable => "recursive common table expressions are not modeled; use nonrecursive WITH definitions"
  | .compoundOrderByTerm => "this ORDER BY term of a compound SELECT is not modeled, because the model cannot match it with a result column as SQLite does, or SQLite then names a result column at random; order by a result column number or an AS alias, and give the columns different names"
  | .connectionCounterRead => "last_insert_rowid() in INSERT, and total_changes() in a write that runs trigger programs or foreign-key actions, are not modeled, because the counter changes while the statement runs; read the value in a separate statement"
  | .nondeterministicErrorOrder => "a call of changes(), total_changes(), last_insert_rowid(), random() or randomblob() in a generated column, an index expression or the filter of a partial index is not modeled when the expression has another error, because which error SQLite reports depends on the order of its walk; write the call alone, or remove the other error"
  | .currentSchema => "a MAIN or TEMP qualifier needs an explicit schema observation. Use Script.observeSchemas with Database.withTemp, or omit the qualifier for a single-database read"
  | .initialDatabase => "a table qualified with before is modeled only in a two-state query that is given the initial database, and not with function arguments; remove the schema name or observe the query in a postcondition; a view of the initial database that calls a table function named like a view of the current database, or calls pragma_table_info or pragma_foreign_key_list, is not modeled either, so rename the current view or read the table directly"
  | .alterDrop => "ALTER TABLE DROP COLUMN is not modeled when the table is the parent of a foreign key, when a trigger names the column in UPDATE OF, when the column is the key or the target of a definition that the model does not describe (several kinds of definition still name it, or the text of the definition spells the column with a quote, a table name or another letter case than the declaration), or when the catalog after the drop is outside the model; rebuild the table with CREATE TABLE, INSERT SELECT, DROP TABLE and ALTER TABLE RENAME"
  | .alterRename => "ALTER TABLE RENAME is not modeled when a view or trigger of the schema has a name that the model cannot rewrite as SQLite does (a column that a join merged, an INSERT with ON CONFLICT clauses in a trigger, a trigger statement that fails only when it runs), when a CHECK text has a double quote that no name covers, or when the new name is outside the model; drop and create the object again, or rename the table before you create the object"
  | .foreignKeyMismatchOrder => "PRAGMA foreign_key_check without a table name is not modeled when two or more tables have a foreign key mismatch, because SQLite checks the tables in an internal order; name the table, for example PRAGMA foreign_key_check(t)"

end Belay.Sqlite.Model
