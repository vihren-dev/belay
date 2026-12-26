# Supported subset

The model handles SQL in three layers (ADR 0008). The frontend maps the pinned
SQLite syntax tree to statement syntax. Lean resolves the syntax against the
catalog. The execution semantics runs the resolved statements. Each layer has a
boundary of its own.

## Statement syntax

The frontend maps these statements, and refuses every other statement as
`UNSUPPORTED` at its byte range:

- `CREATE TABLE` with column definitions (name, declared type text, `NOT NULL`,
  `PRIMARY KEY` with its sort order and optional `AUTOINCREMENT`, `UNIQUE`, `COLLATE` (ADR 0014, slice 3), `CHECK`
  and `REFERENCES` (slice 4), `[GENERATED ALWAYS] AS (expr) [VIRTUAL | STORED]` (slice 5),
  and `DEFAULT` with a literal, a signed number, a time keyword, a name or a supported parenthesized expression), table `PRIMARY KEY` and `UNIQUE` constraints over plain column
  names, `CHECK` and `FOREIGN KEY` (slice 4), `CONSTRAINT name` before any constraint,
  and the options `WITHOUT ROWID` (slice 2) and `STRICT` (slice 6), with or without
  `IF NOT EXISTS` (ADR 0030);
- `CREATE [UNIQUE] INDEX [IF NOT EXISTS]` with key terms, each a column name or an expression with
  an optional `ASC` or `DESC`, and an optional `WHERE` filter (ADR 0014, slice 1);
- `ALTER TABLE … ADD [COLUMN]` with one column definition, `ALTER TABLE … RENAME TO name` and
  `ALTER TABLE … RENAME [COLUMN] a TO b` and `ALTER TABLE … DROP [COLUMN] a` (ADR 0019, D4). A drop
  removes the column and its cells, keeps the other cells, the rowids and the table order, and fails with the
  error of SQLite when a key, an index, a CHECK constraint, a generated column, a foreign key, a view or a
  trigger still depends on the column (restriction `alter-drop` for the cases outside the model). The table
  rebuild of the guide runs step by step: `CREATE TABLE`, `INSERT … SELECT`, `DROP TABLE` and a rename of the new
  table to the name of the dropped one, which gives the foreign keys of the children their parent again; with
  enforcement on, the `DROP TABLE` cascades, and with enforcement off the children keep their rows;
- `DROP TABLE [IF EXISTS] name` and `DROP INDEX [IF EXISTS] name` (ADR 0014, slice 7);
- `BEGIN` (optionally `DEFERRED`, `IMMEDIATE` or `EXCLUSIVE`), `COMMIT`/`END` and `ROLLBACK`, optionally with
  `TRANSACTION`;
- `INSERT INTO table [(columns)] VALUES` with one or more rows, or
  `INSERT INTO table DEFAULT VALUES` for one row of defaults;
- `INSERT INTO table [(columns)] SELECT …` and `REPLACE INTO table … SELECT …`, with the
  clauses and `RETURNING` of `INSERT … VALUES` (ADR 0019, D4). The rows come from the query of
  the form that the model describes. SQLite may read a table by its scan or by one of its indexes,
  so such a statement has one possible execution for each order, and the first is the model's own
  run. The statement is not described when the model cannot state the order of the rows of the
  query or its failure, when a trigger or a foreign key to check applies and the query has more
  than one order, or when SQLite may copy the rows under rowids that the model does not assign;
- `UPDATE table [AS alias] SET column = value, … [WHERE expression]`;
- `DELETE FROM table [AS alias] [WHERE expression]`, which removes each row for which the
  expression is true (slice 3c). For a top-level UPDATE or DELETE on `t AS x`,
  use `x` to qualify columns in expressions and correlated subqueries. An inner
  source can hide that alias. Write the destination column without a qualifier,
  as in `UPDATE t AS x SET b=x.b+1 RETURNING t.b`. In `RETURNING`, only the
  original table name qualifies the columns. Trigger steps do not allow AS.
- `RETURNING columns` after `INSERT … VALUES`, `INSERT … DEFAULT VALUES`, `UPDATE` and `DELETE`, with result
  columns as in `SELECT`, over each written or deleted row (slices 3a and 3c); an
  aggregate and `source.*` are SQLite's prepare errors, and a rowid name in
  `RETURNING` is a model restriction;
- `SELECT columns FROM tables [WHERE …] [GROUP BY …] [ORDER BY … [ASC|DESC]]
  [LIMIT n [OFFSET m]]`, whose result columns are `*`, `source.*` or expressions
  with an optional alias (ADR 0012, slice 1). Without `FROM`, the source is one row
  with no columns (slice 6a), which `WHERE` keeps or removes; aggregation, grouping,
  `ORDER BY` and `LIMIT` then apply as for any query, so `SELECT count(*) WHERE 0` is one
  row with 0. A `GROUP BY` term is a column, a result alias, an integer that names a
  result column (also under parentheses, unary plus and minus or `COLLATE`; out of range is
  SQLite's error), or any expression that `WHERE` accepts, compared without affinity under
  its collation (ADR 0030, D4); a result alias inside a larger term and a subquery are model
  restrictions, and an aggregate is SQLite's error. `LIMIT ?` and `OFFSET ?` read the bound value when the query starts, LIMIT
  first and OFFSET only when the LIMIT is not 0, and convert it as SQLite's
  `OP_MustBeInt` does; a value that is not an integer then fails the statement with
  `datatype mismatch`. A negative LIMIT has no limit, and a negative bound OFFSET skips
  no rows (ADR 0019). `*` is SQLite's `no tables specified`. `FROM` is one table, or tables joined
  left to right with `,`, `JOIN`, `INNER JOIN`, `CROSS JOIN` (with an optional `ON`)
  and `LEFT [OUTER] JOIN … ON`, and `RIGHT [OUTER] JOIN` and `FULL [OUTER] JOIN`
  with an optional `ON` (slice 4c), which add each right row that no row of the left
  tables matches, with NULL in their columns; each table may have an alias (`t AS x` or `t x`), and
  a column may be qualified as `source.column` (slice 4). An unqualified name that
  names a column of two sources is SQLite's `ambiguous column name`. An inner or left
  join may have `USING (columns)` instead of `ON`, or start with `NATURAL`
  (slice 4b): the join compares each named column, or each column name of the joined
  table that the left tables also have, with the left-most such left column, and `*`
  and unqualified names no longer see the right column of each pair. A `USING` name
  that is not in both inputs and `NATURAL` with `ON` or `USING` are SQLite's prepare
  errors. In a right join a merged name is the right column, with its affinity, and in
  a full join the coalesce of both, which has no affinity; in a query with a right or
  full join, each generated condition compares the coalesce of every left column of the
  name, and a left table that does not merge the name is SQLite's
  `ambiguous reference to a in USING()`; `*` and `x.*` of a table left of a right or
  full join show such a merged name (slice 4d).
- Subqueries in the expressions of a `SELECT` (ADR 0018, slice 1): `EXISTS (q)`, `NOT
  EXISTS (q)`, `x IN (q)`, `x NOT IN (q)` and the scalar subquery `(q)`, where `q` is a
  `SELECT` as above and may name the columns of the queries around it. A name resolves in
  its own query first, then outward. `EXISTS` is 1 or 0; a scalar subquery is the first
  value of its first row, or NULL without a row, and has the affinity of its result
  column; `IN` compares under the affinity and collation of its operand and the
  subquery's result column, and is NULL when no row matches and the subquery gives a
  NULL. A scalar subquery or `IN` subquery with another number of result columns than
  one is SQLite's `sub-select returns N columns - expected 1`. When rows tie, SQLite's
  plan can choose the first row of a scalar subquery and the rows of an `IN` window, so
  a new order-sensitive read of a raw scan can remain unmodeled. A SELECT can give a
  permitted sample when its linked expression reads succeed. For example, on text values
  'a' and 'A' under NOCASE, `SELECT (SELECT DISTINCT x FROM t)` can give either spelling.
  An independent scalar on the one-row seed lists both possible heads of tied literal
  `UNION ALL` terms. A scalar on one outer table lists a choice for each distinct enclosing key.
  A correlated `IN` with `LIMIT 1` lists the truth values from both possible windows.
  An independent cut `IN` on these terms gives the sample in written term order.
  A certificate can select a different tie order.
  Repeated reads of one subquery at the same enclosing key share its choice. The values of `INSERT`, the `SET` values and the `WHERE` of `UPDATE`, and the
  `WHERE` of `DELETE` may have subqueries too, which read the database before the write.
  A top-level UPDATE can read its target when the entire WHERE clause is
  one IN or EXISTS test. NOT EXISTS and combinations with AND or OR
  keep the self-read restriction. For example,
  `UPDATE t SET e=e+1 WHERE a IN (SELECT a FROM t)` tests membership.
  `UPDATE t AS x SET e=e+1 WHERE EXISTS(SELECT 1 FROM t WHERE t.a<x.a)`
  updates each row that has a smaller peer. Use a single ordinary rowid table,
  an unchanged projection and an optional filter on unchanged cells. A fixed outer
  row can supply values to the filter. The query must have no joins, grouping,
  ordering, window functions, nested queries, function calls, compound terms,
  `DISTINCT`, `LIMIT`, `OFFSET` or `HAVING`. Leave the primary key unchanged.
  A trigger on the target or affected foreign key prevents this exception.
  Under the same write restrictions, a single scalar subquery in SET can count
  the rows of the target table that pass a simple filter. The filter can compare
  unchanged cells with the current outer row. For example, `UPDATE t SET b=(SELECT count(*)+2 FROM t)`
  assigns the same value to every row. The count can stand alone or participate
  in arithmetic with literals and parameters.
  A subquery in an `ON` condition, a
  `json_each` argument, `RETURNING`, `ON CONFLICT` or a schema statement is
  refused or a restriction.
- A SELECT in `FROM` or `JOIN` supplies every result column, with an optional alias,
  qualification and star expansion. Column names, affinities and collations follow SQLite,
  including compound sources and duplicate names. A derived source has no implicit rowid.
  It may read permitted enclosing-query bindings, but cannot read a sibling FROM source.
  The library primitive `Resolved.Source.subquery index width` reads the complete
  result rows of an indexed query in the statement's context. It supports the existing joins,
  keeps enclosing-query cells through NULL extension, and reads each linked source at its
  occurrence. A nested window can select different rows. For example, on 3, 2, 1,
  `SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x` permits both 1, 2 and 2, 3.
  A demanded ungrouped SUM can report integer overflow through a direct projection.
  A zero outer LIMIT skips the source. An uncertain ending can leave the query unmodeled.
- Ordinary nonrecursive `WITH` definitions use the same query sources. Explicit column
  lists, forward references, repeated uses and nested name shadowing are supported.
  Each use can read its permitted enclosing-query bindings. Unused definitions are not
  prepared. WITH also prefixes the supported INSERT VALUES, UPDATE and DELETE forms;
  nested definitions can occur in their scalar subqueries. Actual recursion, the
  `RECURSIVE` keyword and both materialization hints remain model restrictions.
  Invalid circular references and column counts retain SQLite's preparation errors.
  Nested WITH also resolves in supported trigger expressions. Execution remains
  unmodeled when a trigger body both writes and uses a subquery; successful
  preparation does not remove that existing runtime restriction.
  Views are query sources too; see the paragraph on `CREATE VIEW` below.
- Compound `SELECT` (ADR 0019, D3): `UNION ALL`, `UNION`, `INTERSECT` and `EXCEPT` of
  `SELECT` terms as above, from left to right, as a statement and as the `q` of `EXISTS`,
  `IN` and a scalar subquery. Two rows are equal when each column compares equal under the
  compound column's collation, without affinity, and NULL equals NULL; the collation of a
  column is that of the left-most term whose expression has one, else `BINARY`. The columns
  have the names of the left-most term; when SQLite sorts the compound as
  `SELECT * FROM (compound)` (an operator other than `UNION ALL` and an `ORDER BY` term with
  `COLLATE`), they have the names of that subquery's columns, such as `a` for `a COLLATE NOCASE`
  and `a:1` for a second column `a`. `ORDER BY`, `LIMIT` and `OFFSET` apply to the whole
  compound; an `ORDER BY` term is a column number, an `AS` alias of a term or an expression
  equal to a result expression of a term, else SQLite's prepare error. `x IN (q)` reads the
  affinity and the collation of the right-most term's column, and a scalar `(q)` its affinity.
  After the `ORDER BY COLLATE` rewrite, IN reads derived-column metadata: the left-most
  expression's collation and the compound's source-column affinity. This affinity comes from
  the first term with an affinity, weakened to BLOB when another term can have a conflicting
  type. A scalar subquery still supplies no collation.
  When rows that are equal differ, such as `'a'` and `'A'` under `NOCASE`, SQLite's plan
  chooses the row that `UNION` keeps, and the statement is not described. A `VALUES` term, a
  compound as an `INSERT` source and as a statement of a trigger body are refused.

Expressions are `NULL`, numeric, string and blob literals, the time keywords,
names, unary `-` and `+`, and `=`. Inside a `SELECT`, they may also be the other
comparisons, `IS` and `IS NOT`, `AND`, `OR`, `NOT`, `IS NULL` and its forms,
parentheses, `COUNT(*)`, `COUNT`, `MIN`, `MAX`, `SUM` and `AVG` of one argument, the arithmetic
operators `+`, `-`, `*`, `/` and `%`, unary `-` and `+` of any expression,
`CAST(expression AS type)`, and `COALESCE` of two or more arguments (ADR 0012,
slice 2), `x [NOT] IN (values)`, also with an empty list, which compares under the affinity
and the collation of `x` (a list of one constant value is SQLite's `x = +c`), `x [NOT]
BETWEEN a AND b` as `x >= a AND x <= b`, `CASE` with and without a base (a base compares as
`=` does), and `x || y`, NULL with a NULL operand (ADR 0018, slice 2), aggregates inside the
expressions of the result columns, `HAVING` and `ORDER BY` of a query, such as `count(*) + 1`,
`HAVING` with and without `GROUP BY`, where a column outside an aggregate reads one row of
the group. In a query statement of one query block that is not compound and has no subquery
and no derived source, each such reader may read each row of the group, and the aggregates
`group_concat`, `string_agg`, `json_group_array`, `json_group_object`, `jsonb_group_array`
and `jsonb_group_object` may read the rows
of the group in each order, as a `sum`, `avg` or `total` over REAL values may; `min` and
`max` may give each of the values that compare equal to their result; the readiness check of
such a query gives one of three answers (ADR 0035, D6, D9, D11): when it finds that no choice
fails, a query that is not listable (`Query.listable` is false: a certainty test of a step
before the outermost window does not hold, and the bound `LIMIT` is not 0) gives one
permitted result, and its meaning gives the others, and a listable query lists its results;
when it finds that each choice fails with the same error, the query gives that error; when
it refuses, for example for a `SUM` that overflows in some orders of the rows, the query is
not described. At a permitted output, a result claim applies to the sample and every canonical
ranked result of the statement meaning. `Holds` requires a row in each result. `Empty` requires zero
rows in each result. Output equivalence compares the lists that the two meanings permit.

For that one permitted result, and in each other query, a column reference outside an aggregate is evaluated,
in a group that has a row, on the first row of the group in the order of the source (an
aggregate query without `GROUP BY` over no rows evaluates it on a row of NULL values), or,
when the query has `min` or `max`,
the first row that gives the last distinct such call in the order result columns, `ORDER BY`,
`HAVING` (the last row when the call's operand is NULL on every row); the result column
associated with a grouping term gives the term's value on the first row unless it is a column
under at most `COLLATE`: a number names its result column, and an alias or any other term is
associated with the last result column that is the same expression as the term or as the
aliased expression; SQLite documents the row as arbitrary, and the model follows SQLite's plan
of a full scan, except that with two or more grouping terms SQLite reads an associated column
that `ORDER BY` names from the row of the group, where the model gives the first row (ADR 0030,
D5), and `SELECT DISTINCT`, which keeps one row of each set of
equal rows; when the rows of such a set differ, a query statement of one query block that is
not compound and has no subquery and no derived source permits each row of the set (ADR 0035,
D11), and a linked SELECT can also permit these choices in a derived source, CTE, view
or compound term. When a parent reads the order, a newly admitted DISTINCT child must
have certain retained records. A set operation must have certain visible representatives.
An unordered window over a set operation must keep a certain bag. A SELECT can also
list the results of a scalar concatenation. On rows 1 and 2,
`SELECT (SELECT group_concat(x) FROM t)` lists '1,2' and '2,1'. A filter that rejects
both strings gives an empty result. An independent scalar on the one-row seed can also
read a fixed ranking with ties. Each row in its first nonempty group can supply the scalar.
When the input orders or the product of choices exceeds the listing budget,
the output gives the permitted sample in scan order.
If a scalar in WHERE can select overflowing inputs in one order and remove them all in
another, the model can give an unmodeled output.
Writes and trigger steps use the existing certainty checks. Other supported functions include
`json_extract` with one or more paths and the operators `->` and `->>` (slice 6b), `json_type`,
`json_valid`, `json_array_length` and `json` (slice 6c), and
`date`, `time`, `datetime`, `julianday`, `unixepoch` and `strftime` with one time value
or none, which is `now` (slice 6f), and any modifiers, in UTC (slice 6g). ADR 0015,
slice 1, adds the text and type functions `typeof`, `length`, `octet_length`, `lower`,
`upper`, `substr`, `substring`, `instr`, `replace`, `trim`, `ltrim`, `rtrim`, `hex`, `unhex`,
`quote`, `unistr`, `unistr_quote`, `char`, `unicode`, `concat`, `concat_ws`, `ifnull`,
`nullif`, `iif`, `if`, `likely`, `unlikely`, `likelihood`, scalar `min` and `max`, `abs`,
`sign`, `zeroblob`, `like` and `glob`, and the operators `LIKE`, `NOT LIKE`, `GLOB` and
`NOT GLOB` with an optional `ESCAPE`, which are calls of `like` and `glob` with the pattern
first, as in SQLite. Each follows SQLite's `func.c`: text counts UTF-8 characters, `lower`
and `upper` change ASCII letters only, and `LIKE` ignores ASCII case only. A function result
has no affinity. A name that is no function of the pinned library is SQLite's prepare error
`no such function`, and a number of arguments that the function does not accept is `wrong
number of arguments to function`; both come after the errors of the arguments. A
function that can fail while the statement runs, such as `abs` of the smallest integer or a
`LIKE` with an `ESCAPE` of two characters, fails as SQLite does in a query without `FROM`; in a
CHECK constraint, an index key or a generated column it is a model restriction, as a JSON
function is. ADR 0015, slice 2, adds the exact numeric functions `round`, `floor`, `ceil`,
`ceiling`, `trunc`, `sqrt`, `pi`, `degrees`, `radians` and `mod`, which follow SQLite's
`func.c` with the results of the C library for these exact operations, including the sign of
zero (`trunc(-0.5)` is `-0.0`); the transcendental functions (`ln`, `exp`, `pow`, `sin` and
the others) stay `unmodeled-function`. ADR 0015, slice 3, adds the JSON functions
`json_quote`, `json_array`, `json_object`, `json_set`, `json_insert`, `json_replace`,
`json_remove`, `json_patch`, `json_pretty` and `json_error_position`, and the aggregates
`json_group_array` and `json_group_object` of a whole result column. They write an SQL value as
SQLite's `jsonAppendSqlValue` does, and read a text value as JSON only when it has SQLite's JSON
subtype: when it is a direct call of `json`, `->`, one of these functions (except `json_pretty`
and `json_error_position`), or `json_extract` that selects an array or an object or has two or
more paths. A JSON call passed on through `coalesce`, `iif`, `nullif`, `min` or `max` is the
restriction `json-subtype`, also as the operand of a JSON aggregate. The position that `json_error_position` gives for malformed JSON
is not modeled. ADR 0015, slice 4, adds JSONB: `jsonb`, `jsonb_extract`, `jsonb_array`,
`jsonb_object`, `jsonb_set`, `jsonb_insert`, `jsonb_replace`, `jsonb_remove`, `jsonb_patch`,
`jsonb_group_array` and `jsonb_group_object` give SQLite's JSONB BLOB byte for byte, and every
JSON function reads a BLOB argument as SQLite does: JSONB when it passes SQLite's quick check,
else JSON text, and as a stored value the error `JSON cannot hold BLOB values`. The model reads
JSONB that is valid and in the encoding that SQLite's encoder gives for its tree; other JSONB,
such as a BLOB with a header longer than needed, is outside the supported subset. ADR 0015,
slice 5, adds the aggregates `group_concat(x [, separator])`, `string_agg(x, separator)` and
`total(x)` of a whole result column: `group_concat` joins the text of the values that are not
NULL in the order of the group's rows, each after the first preceded by the separator of its own
row, and `total` is the REAL sum of `SUM`'s summation, `0.0` for an empty group. ADR 0015,
slice 6, adds `printf` and `format` with every conversion, flag, width and precision of SQLite's
`sqlite3_str_vappendf` for SQL functions; a width or precision above 100000 is outside the
supported subset. A
`FROM` may end with `json_each(json [, path])` sources, joined by a comma or an inner
`JOIN` with an optional `ON` condition, whose arguments read the sources before them
(slice 6d). A comparison applies SQLite's comparison affinity (ADR 0013, D4): with an
INTEGER, REAL or NUMERIC operand, text that looks like a number compares as that number;
with a TEXT column and no affinity on the other side, a number compares as its text. Any
value is a condition: an integer or REAL is true when it is not zero, and text or a blob
when its numeric prefix is not zero, so `'1ab'` is true and `'abc'` is not. In a write, a
`VALUES` item may be any of these expressions that names no
column: resolution computes its value (slice 3a). A `SET` value may be any of these
expressions over the table's columns, evaluated on the old row, and the `WHERE` of an
`UPDATE` any condition of a `SELECT` (slice 3b). Each written value is then stored as SQLite
stores it in a column of that affinity (slice 3b): for example, the text `'12'`
becomes the integer 12 in an INTEGER column, and an integer becomes text in a TEXT
column. A unique key may have columns of any affinity (slice 5a): two rows conflict when
no key cell is NULL and each pair of stored cells is equal under SQLite's BINARY
comparison, so `1` and `1.0` conflict, while `'a'` and `'A'`, and `1` and `'1'`, do not.
An `INSERT ... VALUES` may have `ON CONFLICT` clauses (slice 5c): `DO NOTHING`, or
`DO UPDATE SET ... [WHERE ...]` whose values read the existing row by its column names
and the proposed row as `excluded.c`. A target is a list of column names, in any order,
that are the columns of one key. The rows are handled in order: the first clause whose
target key has a conflicting row handles the row, and a row that no clause handles is
inserted and checked against every key. A `DO UPDATE` without target on a table with
more than one key is the restriction `conflict-without-target`. `INSERT OR ROLLBACK`,
`ABORT`, `FAIL`, `IGNORE` and `REPLACE`, and `REPLACE INTO`, apply the algorithm to every
key and NOT NULL failure of a row (slice 5d): FAIL keeps the earlier rows, IGNORE skips
the row, REPLACE deletes every row that conflicts on any key (a NULL in a NOT NULL column
is ABORT), and ROLLBACK rolls back the open transaction. A rowid alias mismatch and the
row of `DO UPDATE` are always ABORT. In the schema, a `PRIMARY KEY`, `UNIQUE` or
`NOT NULL` constraint may have `ON CONFLICT algorithm`, its algorithm when INSERT has no
`OR` clause; keys with different algorithms other than REPLACE are the restriction
`mixed-conflict-algorithms`, UPDATE of such a table is `constraint-algorithm-update`, and
REPLACE of a NOT NULL column with a default is `replace-default`. `UPDATE OR`, a target with a direction, collation,
`NULLS` order, qualified name or `WHERE`, `FROM` in writes, sort modifiers in keys,
partial and expression indexes, table
options, `INSTEAD OF` triggers, virtual tables, `EXPLAIN`, the pragmas that the next paragraphs do not name,
`DISTINCT` inside an aggregate call, unsupported table-valued functions in
`FROM`, schema qualifiers outside the APIs below, `NULLS FIRST` and `NULLS LAST`, and
other functions are refused. Names keep
their case as written; quotes are removed as SQLite removes them. Numeric literals
keep their text, and declared types keep their text as SQLite's `sqlite3AddColumn` leaves
it: without a trailing `GENERATED ALWAYS` (ADR 0014, slice 5), then dequoted.

A two-state observation can use `before` for the initial database.
For a read across current schemas, supply two validated images explicitly.
For example, when both tables have an `x` column, use

```lean
(sql r"SELECT m.x, s.x FROM main.t AS m, temp.t AS s").observeSchemas (db.withTemp scratch)
```

An unqualified table searches TEMP before MAIN. A qualifier selects exactly
one schema. Use aliases for columns. Views and nested queries share this
lookup, except that persistent views resolve within their own schema.
A two-state observation starts with an empty TEMP unless a session supplies it.

Use `Script.runSession` or `Sql.runSession` for a sequence of statements.
Pass the returned connection to the next call. For example, a session can
create a TEMP table, populate it with `INSERT INTO temp.t SELECT * FROM main.t`
and roll both images back together. Indexes, foreign keys and sequences
belong to the target schema. The single-image runner cannot select a TEMP
destination. A TEMP trigger can fire on MAIN and write private tables.
Its binding survives a shadow created later. Reloading the schema
resolves the target again. The row engine still excludes executions
combining nested writes and subqueries.

`SqliteProgram.onConnection` runs successive calls on one handle.
Open two handles with the same file key for shared MAIN and independent
TEMP images. A deferred transaction can write TEMP before it reads
MAIN. A peer can commit changes to MAIN during that time. A busy
explicit commit keeps both images until retry or rollback. The model
assumes a rollback journal and sequential stepping.

For separate preparation, use `SqliteSystem.prepareSql` with a handle,
statement key, resolution context, API generation and statement.
`stepSql` supplies the current bindings on each execution. A legacy
statement can return an error on schema change. The later APIs can
resolve it again against the new schema. Use `finalizeSql` to discard
an idle statement. Preparing a TEMP table can open TEMP even if the
caller never steps the statement. `runSession` combines preparation and
execution for one call.

The [execution profile](execution-profile.md) for conformance is unchanged.

Every command retains its original half-open UTF-8 byte span; semicolons in names
and trigger bodies cannot split commands. An empty starting schema is allowed.

## Schema description

`schema.sql` describes the starting catalog. It may contain only `CREATE TABLE`,
`CREATE VIEW`, `CREATE INDEX` and `CREATE TRIGGER`, in an order that SQLite can run: an index or a trigger
follows its table.
A schema statement that SQLite refuses to prepare, for example a second table
with the same name, is `INPUT_ERROR` with SQLite's message. The description may
contain keys, `NOT NULL`, literal defaults, scalar expression defaults, clock defaults, indexes and
the exact native `sqlite_stat1` and `sqlite_stat4` tables, and `INTEGER PRIMARY KEY` rowid
aliases (slice 5b): the column is the rowid; INSERT of NULL or no value gives the next
rowid, another value must be an integer after INTEGER affinity, else SQLite's
`datatype mismatch`, and UPDATE of the alias moves the row. Other defaults and other
reserved names are model restrictions.
A parenthesized DEFAULT accepts literals and supported scalar expressions.
For example, `DEFAULT (3600*12)` supplies 43200. A bare name in `DEFAULT abc`
means text. Inside parentheses a name must be an unquoted boolean keyword.
Column references, subqueries and parameters in a default are preparation errors.
The model excludes calls that require connection counters, random bytes or
application functions. It also excludes calls that can fail unless it can
check that the closed expression succeeds without a clock.

An omitted cell uses the expression value before column affinity applies.
For example, `strftime('%s','now')` supplies text and `unixepoch()` supplies
an integer. Both use the INSERT clock. Each row of one INSERT uses the same
time. The profile uses UTC for `localtime`. An explicit value, including
NULL, bypasses the default. The catalog retains the source text inside the
outer parentheses, including comments.

ADD COLUMN keeps the old-row rules for literals. It requires an empty table
for arithmetic and function defaults, even for `3600*12`. The model excludes
added expression defaults with an outer cast or unary sign where SQLite
can recover a literal for old rows. Signed numeric literals remain available.

With `INTEGER PRIMARY KEY AUTOINCREMENT`, the main database records the
highest allocated key in `sqlite_sequence(name,seq)`. For example, after
you insert 44 and delete it, `INSERT INTO t DEFAULT VALUES RETURNING id`
returns 45. A larger live key also raises the next candidate. Exhaustion
gives `SQLITE_FULL` and rolls back an open transaction. An explicit free
key can still be inserted.

A successful statement publishes its mark even if `OR IGNORE` skipped a
candidate. A failed statement leaves the stored mark alone, including
when `OR FAIL` keeps earlier rows. Transaction rollback restores both
the rows and the mark. Renaming or dropping a table updates its entry.
The sequence table survives the last drop. You can read its columns and
list tables with `SELECT name FROM sqlite_master WHERE type='table'` or
the equivalent query on `sqlite_schema`. Other schema metadata, direct
sequence writes, and automatic inserts with triggers or `DO UPDATE`
remain outside this subset.

`IF NOT EXISTS` (ADR 0030) makes `CREATE TABLE` a statement that does nothing when a
table or a view has the name, and `CREATE INDEX` one that does nothing when an index has the
name, whatever its table, terms, filter or `UNIQUE`. Such a statement outputs nothing, changes
no row and keeps `changes()`, `total_changes()` and `last_insert_rowid()`; SQLite does not
read the rest of the statement, so a body with an error is not an error then. The checks
before the name check keep their errors: a reserved table name, and for an index a missing
table, a view as the table and a reserved table or index name. `CREATE TABLE IF NOT EXISTS`
over an index name and `CREATE INDEX IF NOT EXISTS` over a table or a view name keep their
errors, and with a free name the statement runs as without the clause.

An index has key terms and an optional `WHERE` filter (ADR 0014, slice 1). A term that
is a column name is that column; any other term is an expression over the table's
row. A unique index constrains only the rows for which its filter is true, and two
rows conflict when every term is equal and none is NULL. A `CREATE INDEX` in the
migration builds the index over the existing rows; a unique index over rows that
conflict fails with SQLite's constraint error and leaves the catalog unchanged. An
`ON CONFLICT` target names only a key of columns without a filter. SQLite's prepare
errors apply: a qualified name in a term, `CURRENT_TIME`, `CURRENT_DATE` and
`CURRENT_TIMESTAMP` in a term or the filter, and an aggregate. The same error applies
to a call of `changes()`, `total_changes()`, `last_insert_rowid()`, `random()` or
`randomblob(n)` in a term or the filter, and in a generated column: SQLite gives
`non-deterministic functions prohibited in ...`. When the expression has another error,
for example a missing column or an aggregate, SQLite reports one of the two errors by the
order of its walk of names, which the model does not follow, so the restriction
`nondeterministic-error-order` applies. A string literal as a
term, a date and time function, a JSON function and a rowid name in the filter are
model restrictions.

For a plain UPDATE that passes the final constraint checks, the model also
compares each new unique key with the old key of every other row. When two
such keys conflict, the statement is outside the model. SQLite can reject
the write before it updates the other row. This applies to expression keys
and to partial indexes whose filter changes during the UPDATE.

A `WITHOUT ROWID` table (ADR 0014, slice 2) needs a primary key, else SQLite's
`PRIMARY KEY missing on table t`. Its key columns are NOT NULL, `INTEGER PRIMARY KEY` is
no rowid alias, and `rowid`, `_rowid_` and `oid` that name no column are
`no such column`. A full scan returns its rows in primary-key order, descending for
`PRIMARY KEY DESC`, and UPDATE and DELETE with `RETURNING` return them in that order; a
table with a rowid returns them in rowid order.

A CHECK constraint (ADR 0014, slice 4) is a condition over a row of its table, resolved
when the table is defined, after the other checks of the definition, with SQLite's prepare
errors: `no such column`, an aggregate as misuse, and the profile's `DQS_DDL`. INSERT,
UPDATE and `DO UPDATE` check each written row: NOT NULL first, then CHECK, then the unique
keys. A CHECK fails when its condition is false, read as a number; NULL passes. A failure
is SQLite's constraint error with the statement's `OR` algorithm, else ABORT: IGNORE skips
the row, REPLACE acts as ABORT, and SQLite ignores the conflict clause of a table CHECK.
ADD COLUMN with a CHECK checks the existing rows with the new default and fails with
result code 1 when one fails. A time keyword, a date and time function, a call of `changes()`, `total_changes()` or
`last_insert_rowid()`, or a JSON function in a CHECK is the restriction `check-function`, and a CHECK of ADD COLUMN that SQLite
cannot resolve is `add-column-check-error`, as SQLite reports it while the statement runs.
The catalog keeps each `REFERENCES` clause and `FOREIGN KEY` constraint with its `ON DELETE`
and `ON UPDATE` actions, as `PRAGMA foreign_key_list` reports it, and whether it is
`DEFERRABLE INITIALLY DEFERRED`. With foreign keys off, SQLite's default, a foreign key has no
effect on writes apart from its prepare errors; enforced foreign keys are described below. A
record without an execution profile and with a foreign key is out of scope, as its setup may
have turned foreign keys on. A CREATE TABLE with constraints and defaults runs in the
migration as in the schema.

Recursive triggers (ADR 0019, D2) are on when the execution profile turns them on.
`PRAGMA recursive_triggers = value`, with the values of `PRAGMA foreign_keys`, changes the
setting also inside a transaction, and `PRAGMA recursive_triggers` is one row with the column
`recursive_triggers`, 1 or 0. The triggers below describe the effect of the setting.

Foreign keys (ADR 0018, D4) are on when the execution profile turns them on.
`PRAGMA foreign_keys = value` (`on`, `off`, `yes`, `no`, `true`, `false`, `0` or `1`) changes
the setting outside a transaction and does nothing inside one, and `PRAGMA foreign_keys` is one
row with the column `foreign_keys`, 1 or 0. With foreign keys on, `INSERT`, `UPDATE`, `DELETE`,
the rows that `REPLACE` deletes and the implicit `DELETE` that `DROP TABLE` runs for a table
that foreign keys reference count violations as SQLite's `sqlite3FkCheck` does, row by row in
rowid order (primary-key order for a `WITHOUT ROWID` table), and a statement that ends with a
count other than zero is `FOREIGN KEY constraint failed` and changes nothing. A child key
looks up its parent under the parent index's affinity and collation, a parent row finds its
child rows as `parent = child` compares them, and a child key with a selected NULL column needs no
parent. The actions `CASCADE`, `SET NULL`, `SET DEFAULT`, `RESTRICT` and `NO ACTION` run after
each deleted row and after each updated row whose parent key changes, also in chains and for a
table that references itself, with every constraint of their rows ABORT. A write that
processes a foreign key whose parent key is no primary key or `UNIQUE` index is
`foreign key mismatch`, and one whose parent table does not exist is `no such table`, except in
the implicit `DELETE` of `DROP TABLE`. A deferred foreign key is the restriction
`deferred-foreign-key`, `ON CONFLICT DO UPDATE` on a table with a key to check is
`foreign-key-upsert`, and a write whose actions nest deeper than the trigger depth limit, or
whose `REPLACE` deletes more than one row with foreign keys, is not described.

Action assignments use the selected child columns in parent-key order, including repeated
targets. For a mapping that selects child `x` twice, CASCADE, SET NULL and SET DEFAULT leave
unused child `y` unchanged. UPDATE OF triggers use these assigned columns; constraint checks
also include generated columns that depend on them. A generated dependent column is not an
assigned column for UPDATE OF matching. Parent scans and child lookups can use different
affinities, so enforcement alone does not imply the row-reference atom described below.

`PRAGMA table_info(t)` and `PRAGMA foreign_key_list(t)` (ADR 0019, D2), also with `= t`, give
SQLite's rows for the catalog of their time. `table_info` has one row for each column that is
not generated, with its declared type, its NOT NULL, the text of its default and its position
in the primary key; `foreign_key_list` has one row for each column of each foreign key, newest
key first. A missing table gives no rows. For `table_info`, a table of SQLite's own, such as
`sqlite_schema`, is the restriction `system-table`; `foreign_key_list` gives no rows for it. In
`FROM`, `pragma_table_info('t')` and `pragma_foreign_key_list('t')` give the same rows, and
their cells have no affinity. A name of their hidden columns `arg` and `schema` is the
restriction `table-function`, because SQLite gives a condition on such a column to the pragma
as an argument.

A view body may call `pragma_table_info` and `pragma_foreign_key_list`. The model treats the
schema as trusted, the default of the profile, so these calls work in a view. Native SQLite
refuses them as an unsafe use of a virtual table only after `PRAGMA trusted_schema=OFF`, which
the model does not support.

`PRAGMA integrity_check` and `PRAGMA quick_check` (ADR 0019, D2), alone or with a value in
parentheses or after `=`, check the rows of every table, or of the named table. A decimal
integer is a row limit, without its sign, and 0 is the default limit 100; a name or a string
is a table name, and a missing table fails with `no such table`. The model refuses a real, a
hex integer, an integer above 2147483647 and the words `ON`, `DELETE` and `DEFAULT`. The one
row is `ok` when no check fails. Otherwise each failure gives one row, in SQLite's text: a
`WITHOUT ROWID` row whose primary key equals that of the row before it, a NULL in a NOT NULL
column, a cell that does not fit its `STRICT` type, a false CHECK constraint, and an index entry
that has an equal key to the next entry, for each unique index (`sqlite_autoindex_t_N` for a
constraint). The entries with equal keys are in scan order, except in the index of a UNIQUE
constraint of a `WITHOUT ROWID` table with `PRIMARY KEY DESC`, where SQLite orders them by the
primary key in ascending order. `quick_check` does not check the key order or the indexes. A query without
`ORDER BY` gives the rows as one bag, because SQLite does not promise their order. When two or more tables fail, SQLite's order of the
tables is that of its schema hash table, and the model gives no result. Over an admitted
database, the row `ok` means that the NOT NULL, CHECK, `STRICT` and, for `integrity_check`,
unique constraints of each checked table hold.

`PRAGMA foreign_key_check` (ADR 0019, D2), alone or with a table name, gives one row for each
child row and foreign key that the row does not satisfy, also when foreign keys are off: the
table name, the rowid (NULL for a `WITHOUT ROWID` table), the parent table as the key writes it,
and the `fkid` of the key, in scan order and then in `fkid` order. The child row finds its parent
as a write does. NULL in a selected child-key column satisfies it. The selected mapping can
repeat a column, so NULL in an unused declaration column does not exempt the row. Without a
selected comparison, the NULL test uses the declaration columns. A missing parent table finds no row. A
foreign key whose parent table has no parent key fails at prepare with
`foreign key mismatch - "c" referencing "p"`, before any row. A missing table fails with
`no such table`, and a name of SQLite's own tables is the restriction `system-table`. Without a table name, two or more tables with a mismatch are the restriction
`foreign-key-mismatch-order`, and two or more tables with rows give no result. When the
statement prepares, the form without a table name gives no rows exactly when the database has
`Database.RowReferencesHold` with `database.catalog.foreignKeyMapping`; the named-table form
uses `Table.RowReferencesHold` with that same mapping. These facts describe row comparisons,
not whether the parent schema supports them. `Database.ParentSchemasCompatible` separately
requires a located, catalog-selected mapping for every declaration, including empty child
tables. A missing parent and NULL child keys can give an empty pragma result while that
schema fact fails. An existing nonunique parent instead causes a prepare error.

A supplied `ForeignKeyMapping` is total over child positions and declarations; it cannot omit
a key from either atom. It can retain a parent comparison after a supporting index is dropped.
The row fact then reads child rows, parent rows and parent-column definitions. Its frame laws
transport catalog positions explicitly through DROP. The schema fact also reads eligible
indexes and their selection order, so the same index drop can preserve row truth and break
schema compatibility. Neither foreign-key atom is part of `Database.Valid`.

A generated column (ADR 0014, slice 5) is `VIRTUAL` or `STORED`, and `PRAGMA table_xinfo`
reports it with `hidden` 2 or 3. Its expression resolves over the table's columns after the
CHECK constraints, without the rowid; every write computes the generated values of the
row, in an order that respects their dependencies, stores them with the column's affinity,
and then checks NOT NULL, CHECK and the unique keys. An INSERT without a column list takes
one value for each column that is not generated. SQLite's prepare errors apply: a generated
column in the primary key, a DEFAULT on it, a second `AS` on one column, `rowid` or a
qualified name in its expression, a time keyword, a table whose columns are all generated,
and an INSERT or UPDATE that names a generated column. A loop of generated columns (`generated-loop`), a date and time function or a JSON
function in the expression (`generated-function`) and a `DO UPDATE` of a generated column
(`upsert-generated`) remain model restrictions.

`ALTER TABLE t ADD COLUMN b INTEGER AS (a + 1)` computes a virtual value for
every existing row. Expressions may read earlier virtual or stored values.
The column's affinity applies before NOT NULL, STRICT and CHECK tests.
The first failing row in table scan order determines the error. A failure
leaves the table and its rows unchanged. SQLite 3.51.0 accepts a STORED
addition on an empty table and rejects it at step on a populated table.
A generated REFERENCES column can leave an old row without a matching
parent. New writes still obey foreign-key enforcement.

A `STRICT` table (ADR 0014, slice 6) admits only the declared types `INT`, `INTEGER`,
`REAL`, `TEXT`, `BLOB` and `ANY`, with ASCII case ignored; another type and a column
without a type are SQLite's prepare errors. After the column's affinity applies, a value
whose storage class does not fit the type fails the statement with SQLite's constraint
error, for example `cannot store TEXT value in INTEGER column s.i`: `INT` and `INTEGER`
take integers, `REAL` integers and reals, `TEXT` text, `BLOB` blobs, and NULL fits every
type. `ANY` takes every value as written, with no affinity, also in a DEFAULT. Each
primary-key column other than the rowid alias is NOT NULL, with ABORT unless it declares
its own NOT NULL, as in SQLite. The type
check comes after NOT NULL and before CHECK and the unique keys, covers UPDATE, `DO
UPDATE` and generated columns, and acts as ABORT under every conflict algorithm. ADD
COLUMN to a `STRICT` table with a type that it does not admit, or with a default that does
not fit the type, is a model restriction (`add-column-strict-type`), because SQLite reports
it only while the statement runs.

`DROP TABLE` (ADR 0014, slice 7) removes the table, its rows and its indexes, and `DROP
INDEX` removes one index; the later catalog objects move to lower positions, and later
statements resolve against the catalog without the dropped objects. A ROLLBACK brings a
dropped object back with its rows. SQLite's prepare errors apply, with names compared with
ASCII case ignored: `no such table` and `no such index`, also for an object of the other
kind, which `IF EXISTS` turns into a statement that does nothing, and `table sqlite_master
may not be dropped` for SQLite's schema tables under any of their names, also with `IF
EXISTS`. The catalog does not name the indexes of UNIQUE and PRIMARY KEY constraints, so a
DROP INDEX of another name that begins with `sqlite_autoindex_` is a model restriction
(`drop-constraint-index`). With foreign keys on, `DROP TABLE` first deletes the rows of a table
that foreign keys reference, with their actions, and fails when a violation remains.

`CREATE [TEMP] TABLE [IF NOT EXISTS] name AS select` prepares the source
against the original schema. The new table has inferred column names and
types, no constraints and consecutive rowids starting at one. Rows that
tie can receive different rowids in different executions. A source
failure leaves no new table. An existing target can skip the source
under `IF NOT EXISTS`. See [the materialization contract](records/adr37-ctas.md).

`CREATE VIEW [IF NOT EXISTS] name [(columns)] AS select` and `DROP VIEW [IF EXISTS] name`
(ADR 0019, D5) keep the view in the catalog as the `SELECT` syntax, not as resolved rows. SQLite
reads the view when a statement uses it, so the view can name a table that does not exist yet,
and a later `DROP TABLE` or `CREATE TABLE` changes what the view reads. A use of the view in
`FROM` expands the stored query like a derived table, with the column names of the optional
list or of the query. Names of tables, views and indexes share one namespace, so `already
exists`, `use DROP VIEW to delete view` and `use DROP TABLE to delete table` apply as in SQLite.
A view that names a missing table or reads itself fails when a statement uses it, with SQLite's
preparation error. A view has no stored rows: the observation of the catalog reads them by
running `SELECT * FROM view`. Schema-qualified definitions and TEMP
views require a session. The model refuses `INSTEAD OF` triggers and a
view as the argument of a table-valued pragma.

A view has no `INSTEAD OF` trigger in the model, so a write to it fails as in SQLite:
`INSERT`, `REPLACE`, `UPDATE` and `DELETE` give `cannot modify v because it is a view`, with
the name as the catalog spells it, and they do not look at the rest of the statement. `CREATE
INDEX` on a view gives `views may not be indexed`, `ALTER TABLE ... ADD COLUMN` gives `Cannot
add a column to a view`, and `CREATE TRIGGER` with `BEFORE` or `AFTER` gives `cannot create
BEFORE trigger on view: v` or the same with `AFTER`, after the checks of the trigger name. The
rows of an `INSERT` with different widths are the one error that comes first, as in SQLite.

`PRAGMA table_info(view)` and a write to a view first read the columns of the view, as
`SELECT * FROM view` gives them now. `table_info` lists the name, the normalized declared type
or the empty text, `notnull` 0, `dflt_value` NULL and `pk` 0 for each. SQLite reads the columns
only to describe them, so it does not check everything that a query on the view checks. A view
that names a missing table or reads itself, a missing column or function, an ORDER BY or GROUP
BY term out of range, or an ambiguous column gives the preparation error of the query, for
the pragma and for a write. The width of the view's own list of column names is not checked:
`table_info` lists the names of the list, in order and without types, and a write gives
`cannot modify`. A subquery with the wrong number of columns, an aggregate in the wrong place
and the other errors that SQLite finds only when a statement runs the view are the restriction
`view-body-check`. So is the same list-width mismatch in another view that the view reads, and
a missing column in a view that a trigger body writes to, because SQLite resolves `new.a` and
`old.a` there. `PRAGMA foreign_key_list` of a view has no rows, as in SQLite.

`CREATE TRIGGER [IF NOT EXISTS] name [BEFORE|AFTER] INSERT|UPDATE [OF columns]|DELETE ON table
[FOR EACH ROW] [WHEN condition] BEGIN statements END` (ADR 0018, D5) has a body of `INSERT ...
VALUES`, `UPDATE`, `DELETE` and `SELECT` statements, and `DROP TRIGGER [IF EXISTS] name`
removes one trigger. Trigger names have a namespace of their own, and `DROP TABLE` drops the
triggers of its table. SQLite's prepare errors apply: `no such table`, `trigger ... already
exists`, which `IF NOT EXISTS` turns into a statement that does nothing, `cannot create
trigger on system table`, `no such trigger`, which `IF EXISTS` turns into a statement that does
nothing, and `RAISE() may only be used within a trigger-program` for `RAISE` outside a
trigger. A write resolves the program of every trigger that it may fire, also through the
statements of those programs and the foreign-key actions, as SQLite prepares them with the
write: a name that a body or a `WHEN` condition cannot resolve, such as `OLD` in an `INSERT`
trigger or a missing table, is a prepare error of the write. `NEW` and `OLD` are seen only as
qualified names; a source of the same name in the query wins for its columns. A reference to
them has the collation of its column and, as in SQLite, no affinity: in a trigger on
`t(a INTEGER)`, `new.a = '1'` is 0 for the value 1. `RAISE` in a
trigger is modeled as the one result column of a `SELECT` without `FROM`, alone or as a result
of its `CASE` (`raise-form` elsewhere); `ON CONFLICT DO UPDATE` in a body, a function that can fail in a write of a body that no
earlier rule restricts (in the `VALUES` of an `INSERT` it is `constant-function-error`, as in a
statement), a call of `changes()`, `total_changes()` or `last_insert_rowid()` in a body or a `WHEN`, and a `WHEN` with a subquery or a function that can fail are `trigger-form`; a `BEFORE UPDATE` or `BEFORE DELETE`
trigger that writes its own table is `trigger-writes-own-table`; and two triggers of one table,
time and event in the starting schema are `schema-trigger-order`.

A write with triggers runs row by row, as with foreign keys on, in rowid order (primary-key order
for a `WITHOUT ROWID` table). For each row, the `BEFORE` triggers run after the rowid alias
check (`datatype mismatch`) and, when the table has a `BEFORE` trigger of the event, the types
of a `STRICT` table, and before NOT NULL, CHECK and the unique keys; the `AFTER` triggers run
after the row is written and after its foreign-key actions. Of the triggers of one time and
event, the one created last runs first. `WHEN` is evaluated for each row, and NULL and false
skip the trigger. In a `BEFORE INSERT` trigger, `NEW` of a rowid alias is -1 when the row gives
NULL. A body statement runs with the conflict algorithm of the statement that fired it when
that has one, else with its own; the writes of foreign-key actions pass on ABORT.
`RAISE(IGNORE)` ends the row: the rest of its trigger, the triggers after it, and in a `BEFORE`
trigger the row's own write. `RAISE(ABORT, ...)`, `RAISE(FAIL, ...)` and `RAISE(ROLLBACK, ...)`
fail the statement as a constraint failure with that algorithm. With recursive triggers off,
SQLite's default, a trigger does not run while it already runs, and the rows that `REPLACE`
deletes fire no `DELETE` trigger. With them on (ADR 0019, D2), a trigger also runs while it
already runs, and the rows that `REPLACE` deletes fire the `DELETE` triggers, whose body
statements run with the algorithm REPLACE. The implicit `DELETE` of `DROP TABLE` fires no
`DELETE` trigger; the writes of foreign-key actions fire the triggers of the child table. The
change count of a statement counts its own rows only. A write whose programs need more nested
frames than the trigger depth limit is not described: SQLite counts the frame of a program when
it starts the program, also when its `WHEN` condition is false. An `UPDATE` of a body that
fails a constraint under an inherited algorithm other than ABORT, and a write whose statement or
body statement has subqueries while a trigger or an action changes a table are not described. In a trigger, a qualified table
name, `INDEXED BY`, `UPDATE OR`, `UPDATE FROM`, `INSERT ... SELECT`, `RETURNING` and a subquery
in `WHEN` are refused.

A collation (ADR 0014, slice 3) is `BINARY`, `NOCASE` or `RTRIM`, with ASCII case of the
name ignored. `NOCASE` compares TEXT with the ASCII capitals folded, and `RTRIM` compares
TEXT without trailing spaces; neither changes a value of another storage class. A column
has the collation of its `COLLATE` clause, else `BINARY`; an index term has that of an
explicit `COLLATE`, else that of its column. A primary key, a `UNIQUE` column and a unique
index compare their terms under these collations, and a `WITHOUT ROWID` table scans in
that order. Resolution decides each collation by SQLite's rules: a comparison uses an
explicit `COLLATE` of its left operand, else of its right operand, else the collation of
a column on the left, else on the right, else `BINARY`; `COLLATE` passes through unary plus
and `CAST`. An `ORDER BY` or `GROUP BY` term, `min` and `max` use the collation of their
expression, and the equality of `USING` and `NATURAL` that of its left column. An unknown name in a column
definition or an index term is SQLite's prepare error `no such collation sequence: %s`;
in any other expression it is the restriction `unknown-collation`, because SQLite looks
the name up only where it uses the collation, and its query planner decides some of
those uses. `COLLATE` in an `ON CONFLICT` target or in a key of a table constraint is
refused.

ADD COLUMN supports literal defaults, with optional NOT NULL and COLLATE. Existing rows
read the default under the column affinity. Without a default they read NULL.
NOT NULL with NULL succeeds on an empty table and fails during execution on a
populated table, retaining the prior catalog and rows. A time keyword, negated boolean or supported nonliteral default
succeeds on an empty table and fails during execution on a populated table with
SQLite's `Cannot add a column with non-constant default` (slice 6e2). With
foreign keys enforced, a REFERENCES column with a default other than an absent default or the
literal NULL fails on a populated table with SQLite's
`Cannot add a REFERENCES column with non-NULL default value`; resolution decides this from the
written default and the foreign-key setting, and an empty table succeeds. The same restrictions on outer casts and signs apply here. Old-row readback can differ from INSERT default
evaluation: TEXT DEFAULT 1.50 reads as 1.50 for old rows.

## Resolution

Lean's `resolve` follows SQLite's name resolution: ASCII-only case folding, one
namespace for tables and indexes, SQLite's affinity rules on the declared type
text, column positions, defaults of omitted INSERT columns, and SQLite's
numeric-literal conversion. Limits come from the execution profile. A statement
that SQLite refuses to prepare becomes its prepare error at its position, for
example `no such table`, `table already exists`, `duplicate column name` or
`too many columns`. The script stops there under autocommit and keeps the
successful prefix. Predicting an error alone never establishes `VIOLATED`.

SQL that SQLite accepts but the model does not describe is a model restriction:
the whole request is `UNSUPPORTED` at the byte range of the refused node. In the
migration these are, among others: `ADD COLUMN` with an unmodeled default expression; rowid column
names; time values; a `SET` value that reads the row for a column of a unique key; a
column named twice. In a `SELECT`: an aggregate inside an expression; a result column
outside `GROUP BY` in an aggregate query; `ORDER BY` terms of an aggregate query
other than result column numbers and aliases; a result column alias in `WHERE`
or inside an `ORDER BY` expression; a query of SQLite's own tables, such as
`sqlite_schema`; other join operators, such as `OUTER LEFT JOIN`; two sources with
the same name; an `ON` condition that names a
table joined after it; `SUM` in a query with `GROUP BY` and `LIMIT` or `OFFSET`; and
`LIMIT` or `OFFSET` other than
an integer literal or a lone parameter, or a negative literal `OFFSET`. Each restriction message says what to
change.

### Restriction registry

Each model restriction has a stable id. A rejection reports it in the field
`restriction`, next to its message, and the conformance predictions record it too.
Under `packages/belay-sqlite-model/Belay/Sqlite/Model/`, the registry is
`RestrictionKind` in `Resolution/Scope/Restrictions.lean`. The ids are in
`Resolution/Scope/Restrictions.lean` and the messages are in
`Resolution/Scope/Restrictions.lean`. Every id has one row in this table;
`tests/restriction_registry_test.py` checks that the table and the registry list the
same ids. `conformance/restriction_examples.py` has, for every id, a schema and a
migration that the resolver refuses with that id, and a test runs each one. Syntax
that the frontend refuses before resolution, such as `DISTINCT` or
`UPDATE OR IGNORE`, has no id. `just restriction-costs` counts, for each id and for each kind
of frontend refusal, the cases of the claimed corpora that it keeps out of scope.

The registry has three parts (ADR 0013, D4), which `RestrictionKind.registry` in
`RestrictionRegistry.lean` gives for each id. *Unsupported* SQL is not yet modeled.
*Undecided* SQL has a result that depends on an internal order of SQLite, which the model
does not predict. *Unrepresented* SQL is SQL that the resolved form cannot express,
although evaluation could decide it: these are the model's own limitations, and the part
should shrink.

#### Unsupported

| Id | Restriction | Introduced by |
| --- | --- | --- |
| `materialization` | A new table needs a translatable source and a supported column list after name and type inference. For example, a bitwise expression in the source prevents creation. | ADR 0037 |
| `schema-statement` | A schema contains only CREATE TABLE, CREATE VIEW, CREATE INDEX and CREATE TRIGGER statements | ADR 0008, ADR 0018 |
| `engine-table` | Engine-managed tables other than sqlite_stat1 and sqlite_stat4 are not modeled | ADR 0008 |
| `rowid-column-name` | Column names `rowid`, `_rowid_` and `oid` are not modeled | ADR 0008 |
| `unmodeled-default` | Use a literal, a time keyword or a supported scalar expression | ADR 0008 |
| `index-string-term` | A string literal as a key term of CREATE INDEX, also a double-quoted name that is no column, is not modeled | ADR 0014, slice 1 |
| `index-date-function` | A date and time function in a key term or the filter of CREATE INDEX is not modeled | ADR 0014, slice 1 |
| `index-json-function` | A JSON function in a key term or the filter of CREATE INDEX is not modeled | ADR 0014, slice 1 |
| `check-function` | A time keyword, a date and time function, `changes()`, `total_changes()`, `last_insert_rowid()` or a JSON function in a CHECK constraint is not modeled | ADR 0014, slice 4 |
| `add-column-check-error` | A CHECK of ADD COLUMN that SQLite cannot resolve is not modeled, because SQLite reports it while the statement runs | ADR 0014, slice 4 |
| `generated-function` | A date and time function or a JSON function in a generated column is not modeled | ADR 0014, slice 5 |
| `generated-loop` | Generated columns that read each other in a loop are not modeled, because SQLite reports the loop while CREATE TABLE runs | ADR 0014, slice 5 |
| `parameter-error-order` | A parameter in a CHECK constraint, a generated column or an index, in an expression where SQLite can also find another error or removes the parameter before it resolves names (`? AND 0`, `? IN ()`), is not modeled | ADR 0019, D1 |
| `drop-constraint-index` | DROP INDEX of a name that begins with `sqlite_autoindex_` and is no catalog index is not modeled, because the catalog does not name the indexes of UNIQUE and PRIMARY KEY constraints, which SQLite does not drop | ADR 0014, slice 7 |
| `add-column-strict-type` | ADD COLUMN to a `STRICT` table with a type that it does not admit, or with a default that does not fit the type, is not modeled, because SQLite reports it while the statement runs | ADR 0014, slice 6 |
| `add-column-constraint` | The added column requires unmodeled default evaluation | ADR 0008 |
| `constraint-algorithm-update` | UPDATE of a table with ON CONFLICT constraint algorithms is not modeled | ADR 0012 amendment 4, slice 5d |
| `replace-default` | REPLACE of a NOT NULL column with a default is not modeled | ADR 0012 amendment 4, slice 5d |
| `insert-column-twice` | A column named twice in INSERT is not modeled | ADR 0008 |
| `update-column-twice` | A column assigned twice in UPDATE is not modeled | ADR 0008 |
| `join-operator` | A join operator that SQLite refuses with `unknown join type`, such as `INNER OUTER JOIN`, is not modeled | ADR 0012 amendment 2; ADR 0013 amendment 2 |
| `system-table` | Queries of SQLite's own tables, such as `sqlite_schema`, are not modeled | ADR 0012 slice 1 |
| `unmodeled-function` | A function of the pinned library that the model does not describe, or a form of it that the model does not describe, such as a window function or `sqlite_version()` | ADR 0012 slices 1, 2, 6b and 6c; ADR 0015 |
| `aggregate-in-expression` | An aggregate where the model does not describe it, such as the argument of a function that can fail, is not modeled | ADR 0012 slice 1; ADR 0018, slice 3 |
| `alias-in-expression` | A result column alias inside WHERE, ON, GROUP BY, HAVING or an ORDER BY expression is not modeled | ADR 0012 slice 1; ADR 0030, D4 |
| `view-body-check` | A view whose query has an error that SQLite finds only when a statement runs the view, such as a subquery with two columns, is not modeled for `PRAGMA table_info` or a write to the view | ADR 0017 |
| `group-by-term` | A subquery is not modeled in GROUP BY | ADR 0012 slice 1; ADR 0014, slice 3; ADR 0030, D4 |
| `bare-column` | A result column outside GROUP BY in an aggregate query is not modeled | ADR 0012 slice 1 |
| `aggregate-order-by` | An `ORDER BY` term of an aggregate query that reads a column outside `GROUP BY` is not modeled | ADR 0012 slice 1; ADR 0018, slice 3 |
| `window-value` | Only an integer literal or a lone parameter is modeled as LIMIT or OFFSET | ADR 0012 slice 1; ADR 0019 |
| `negative-offset` | A negative literal OFFSET is not modeled; a negative bound OFFSET skips no rows | ADR 0012 slice 1; ADR 0019 |
| `table-function` | Only `json_each` with one or two arguments, and `pragma_table_info` and `pragma_foreign_key_list` with one text literal and without a name of their hidden columns `arg` and `schema`, are modeled as table-valued functions in FROM | ADR 0012 slice 6d; ADR 0019, D2 |
| `later-table-in-on` | An ON condition that names a source joined after it is not modeled: SQLite moves it to WHERE without outer joins and refuses it otherwise | ADR 0012 amendment 2; ADR 0013 amendment 2 |
| `function-join` | A table-valued function as the right operand of RIGHT or FULL JOIN, with NATURAL or USING, or before a NATURAL JOIN, is not modeled | ADR 0012 slice 6d; ADR 0013 amendment 2 |
| `later-source-in-arguments` | An argument of `json_each` that reads a later source is not modeled, because the model joins in written order | ADR 0012 slice 6d; ADR 0013 amendment 2 |
| `json-subtype` | A JSON call passed on through `coalesce`, `iif`, `nullif`, `min` or `max` as a value argument of `json_quote`, `json_array`, `json_object`, an edit function or a JSON aggregate is not modeled, because SQLite keeps the JSON subtype through such expressions | ADR 0015, slice 3 |
| `subquery-here` | A subquery outside the expressions of a `SELECT` that the model resolves, such as in an `ON` condition, a `json_each` argument or another statement, is not modeled | ADR 0018, slice 1 |
| `outer-aggregate` | An aggregate in a subquery whose argument reads a column of a query around it is not modeled, because SQLite computes an aggregate whose argument reads only outer columns in the outer query | ADR 0018, slice 1 |
| `deferred-foreign-key` | With foreign keys on, a write that checks a `DEFERRABLE INITIALLY DEFERRED` foreign key is not modeled, because SQLite counts its violations until `COMMIT` | ADR 0018, slice 4 |
| `foreign-key-upsert` | With foreign keys on, `INSERT` with `ON CONFLICT DO UPDATE` on a table with a foreign key to check is not modeled | ADR 0018, slice 4 |
| `raise-form` | `RAISE` in a trigger outside the one result column of a `SELECT` without `FROM`, alone or as a result of its `CASE`, or with a message that can fail, is not modeled | ADR 0018, slice 5 |
| `trigger-form` | A trigger with `ON CONFLICT DO UPDATE` in its body, with a function that can fail in a write of its body that no other restriction covers, with `changes()`, `total_changes()` or `last_insert_rowid()` in its body or `WHEN` condition, with a `WHEN` condition that has a function that can fail or a subquery, or with too many triggers that fire each other, and `ON CONFLICT DO UPDATE` on a table with a trigger, are not modeled | ADR 0018, slice 5 |
| `source-column-name` | A derived source whose duplicate output names need SQLite's random suffix is not modeled; give the columns distinct aliases | ADR 0019, D5 |
| `recursive-common-table` | A recursive CTE is not modeled, including when the WITH clause omits RECURSIVE; use nonrecursive definitions | ADR 0019, D5 |
| `compound-order-by-term` | An `ORDER BY` term of a compound `SELECT` that the model cannot match with a result column as SQLite does, such as an aggregate, or a `COLLATE` term after which SQLite names a result column at random, is not modeled | ADR 0019, D3 |
| `connection-counter-read` | `last_insert_rowid()` in an `INSERT` or an upsert, and `total_changes()` in a write that runs trigger programs or foreign-key actions, are not modeled, because the counter changes while the statement runs | ADR 0024, D2 |
| `nondeterministic-error-order` | A call of `changes()`, `total_changes()`, `last_insert_rowid()`, `random()` or `randomblob(n)` in a generated column, an index expression or an index filter, in an expression with another error of its walk of names, is not modeled, because the error that SQLite reports depends on the order of the walk | ADR 0024, D5 |
| `initial-database` | A table qualified with `before` outside a two-state query that is given the initial database, such as a table in the body of a trigger, and a function or pragma source with that schema name, are not modeled; the model never reads the current table instead. `CREATE VIEW` with such a table in its body is refused with the same restriction, because SQLite refuses it. A function call such as `json_each('[1]')` in the body of a view of the initial database is also refused when the current catalog has a view of the same name, because the model would read the wrong catalog, and a call of `pragma_table_info` or `pragma_foreign_key_list` in such a view body is refused, because SQLite refuses a view over a pragma function in an attached database. A three-part column name needs such a source, so without one it is the ordinary missing-column error, except that a rowid name in it is the restriction `rowid-name` | ADR 0017, S6 |
| `current-schema` | A schema-directed destination requires a session. Use `Script.observeSchemas` for a SELECT over both images. | [Connection schemas](../plans/20261224-connection-schemas.task.md) |
| `alter-rename` | `ALTER TABLE t RENAME TO u` and `ALTER TABLE t RENAME COLUMN a TO b` are checked in SQLite's order (table, new name, system table, view, old column) and then rewrite the catalog as SQLite does: foreign keys, CHECK labels, views and triggers follow the new name, and a view or trigger that does not resolve is the error of SQLite. The statement is refused when a view or trigger of the schema has a name that the model cannot rewrite exactly (a column that a join merged, ON CONFLICT clauses in a trigger, a trigger statement or a view that fails only when it runs, such as an INSERT with too few values or a recursive WITH term with an aggregate), when a column rename finds a CHECK text with a double quote that no name covers, or when the new name is outside the model; drop and create the object again, or rename the table before you create the object | ADR 0019, D4 |
| `alter-drop` | `ALTER TABLE t DROP COLUMN a` is checked in SQLite's order (table, system table, view, column, primary key, UNIQUE column, last column, then the schema tests before and after the edit) and removes the column and its cells. Incoming references retain their selected parent cells as positions shift, including self-references. It is not modeled when a trigger names the column in `UPDATE OF`, when several kinds of definition (a table-level key, a CHECK constraint, a generated column, a foreign key) still name the column, when the text of such a definition spells the column with a quote, a table name or another letter case than the declaration, or when the catalog after the drop is outside the model; rebuild the table with `CREATE TABLE`, `INSERT SELECT`, `DROP TABLE` and `ALTER TABLE RENAME` | ADR 0019, D4 |

#### Undecided

| Id | Restriction | Introduced by |
| --- | --- | --- |
| `row-dependent-key` | A SET value that reads the row is not modeled for a column of a unique key | ADR 0012 amendment 1 (question 1) |
| `conflict-without-target` | DO UPDATE without a conflict target is not modeled for a table with more than one key | ADR 0012 amendment 4 (owner decision 2) |
| `mixed-conflict-algorithms` | Keys of one INSERT with different conflict algorithms other than REPLACE are not modeled | ADR 0012 amendment 4, slice 5d |
| `windowed-group-sum` | SUM in a grouped query with LIMIT or OFFSET is not modeled, because SQLite may stop before an overflowing group | ADR 0012 slice 2 |
| `constant-function-error` | A constant value in VALUES or SET whose JSON function fails is not modeled, because the model does not describe when SQLite evaluates it | ADR 0012 slice 6b |
| `unknown-collation` | COLLATE with a name other than BINARY, NOCASE or RTRIM in an expression is not modeled, because SQLite looks the name up only where its query planner uses the collation | ADR 0014, slice 3 |
| `upsert-generated` | DO UPDATE of a generated column is not modeled, because SQLite refuses it only when a row conflicts | ADR 0014, slice 5 |
| `subquery-fallible-call` | A query without `FROM` that has a subquery and a call that can fail is not modeled, because a value of the subquery that SQLite's plan chooses could avoid the failure | ADR 0018, slice 1 |
| `subquery-reads-target` | A subquery reads the written table outside the stable UPDATE forms. A correlated read can see earlier changes | ADR 0018, slice 1 |
| `distinct-order-by` | An `ORDER BY` expression of `SELECT DISTINCT` that is no result column is not modeled, because SQLite sorts each kept row by the value of a row that its plan chooses | ADR 0018, slice 3 |
| `trigger-writes-own-table` | A `BEFORE UPDATE` or `BEFORE DELETE` trigger that writes its own table, also through the triggers and actions that it fires, is not modeled, because SQLite documents the result as undefined | ADR 0018, slice 5 |
| `schema-trigger-order` | Two triggers of one table, time and event in the starting schema are not modeled, because the schema does not say which one runs first | ADR 0018, slice 5 |
| `foreign-key-mismatch-order` | `PRAGMA foreign_key_check` without a table name is not modeled when two or more tables have a foreign key mismatch, because SQLite reports the first one in the order of its schema hash table | ADR 0019, D2 |

#### Unrepresented

| Id | Restriction | Introduced by |
| --- | --- | --- |
| `rowid-name` | A direct SELECT over one current rowid table can read `rowid`, `oid` and `_rowid_`. Joins, common tables, subqueries and compounds can still refuse these names. An INSERT column list and a SET target without an INTEGER PRIMARY KEY cannot name an implicit rowid. With an INTEGER PRIMARY KEY a SET target assigns that column. | ADR 0012 and ADR 0037 |

## Execution

The execution semantics runs the resolved statements on a database keyed by
catalog position. Transactions and data changes are supplied as SQL, not implied
by a profile. INSERT appends its rows with ordinary automatic rowid allocation;
UPDATE sets its assignments in each row that its filter selects. A `SELECT`
changes nothing; its result rows follow ADR 0012: rows in rowid order, the
`WHERE` filter with three-valued logic, groups, result columns, a stable sort by
the `ORDER BY` terms with SQLite's comparison of values, then the window. As SQLite
promises the order of `ORDER BY` only, the model also gives every result that SQLite may give
(ADR 0018, D6, ADR 0034): each result is ranked rows, the tie groups of the `ORDER BY` terms in
their order (without `ORDER BY`, all rows are one group), each group a bag of rows whose order
SQLite does not promise. The model gives each result in a canonical form: it drops empty groups
and writes a group whose rows are all equal as groups of one row, so a result without rows has
no group. Two results in canonical form permit the same lists exactly when they are equal. A group that `LIMIT` or `OFFSET` cuts gives each choice of as many of its
rows as the window takes. A result permits a list of rows when the list has the groups in their
order, each group in some order of its rows. One result permits the list above, and the
conformance runner checks that one result permits SQLite's rows. To show a result, the model
writes each group in the order of SQLite's comparison, with an integer before a real of the same
value.
Arithmetic, `CAST` and the conversions between text and numbers follow the pinned
SQLite source step by step: integer arithmetic while the result fits in 64 bits,
else double arithmetic; NULL for a division by zero or a NaN result; SQLite's own
text-to-REAL conversion and its 15-digit text of a REAL, which are not correctly
rounded; and `SUM` and `AVG` with SQLite's summation. A `SUM` that overflows the
64-bit integers stops the query with `integer overflow`, unless a later REAL input
makes the sum approximate. JSON functions read JSON and JSON5 text as SQLite 3.51.0
does, and give SQLite's values and rendered JSON text (slice 6b). A JSON function that
fails with `malformed JSON`, `bad JSON path`, the `json_valid` flags error, an argument error
of `json_object` or an edit function, or `JSON cannot hold BLOB values` stops a query without `FROM` where SQLite
certainly evaluates it. Every other statement in which a JSON function may fail is
outside the supported subset for that data, because SQLite skips or folds some
expressions and evaluates a constant `WHERE` term before it reads the rows: a query with
`FROM`, a write, a failure under `AND`, `OR` or `COALESCE`, and JSONB that the model does not
read. The current model supplies one clock value per statement, in
Julian-day milliseconds from the VFS method `xCurrentTimeInt64`. Different
statements may see different values (slice 6e2). SQLite guarantees the same
`now` within one `sqlite3_step()` call. A streamed statement that needs
different readings across steps is outside this model's clock contract. `CURRENT_TIME`, `CURRENT_DATE` and
`CURRENT_TIMESTAMP` give it as SQLite's text `HH:MM:SS`, `YYYY-MM-DD` and
`YYYY-MM-DD HH:MM:SS`, with the seconds truncated; a clock value of zero or less gives
NULL, and a value after the year 9999 gives SQLite's zero date. The date and time
functions read the time value `now`, written or read from a column, as the statement's
clock value, and give SQLite's value for every other time value, NULL for one that SQLite
cannot read (slice 6f). They apply their modifiers from left to right as SQLite does;
`localtime` and `utc` use UTC, the time zone of every execution profile (slice 6g). The clock values are inputs of the
execution: the model fixes no clock. The connection keeps three counters (ADR 0024, slice 1):
the changes of the last write (`changes()`), the total of changed rows (`total_changes()`) and
the rowid of the last inserted row (`last_insert_rowid()`). A statement reads their values from
before the statement. The model follows SQLite's rules for each write, including the rows of
trigger programs and foreign-key actions, which count for the total only, and the rows that
`REPLACE` deletes, which count for none. A counter that the run does not know ends the run at a
statement that reads it. The environment of the surface gives the counters at the start of a run:
`Env.default` knows none, so a statement reads a counter only after a write of the run has set it,
and `Env.newConnection` gives 0 to each counter. The reads
that the model does not describe are the restrictions `connection-counter-read`,
`check-function`, `unmodeled-default` and `trigger-form`. Literal writes
have checked data-domain obligations: existing key cells and filter cells must
be integers or NULL, existing constraints must hold, and the random-search branch
at the maximum rowid is outside the admitted domain. New NOT NULL and uniqueness
violations are modeled statement failures; unsupported coercions or comparison
classes are not invented SQLite error outcomes.

An error inside a transaction does not imply rollback. The model distinguishes
the connection-visible state from its committed snapshot when a transaction
remains open. The model does not report a final uncommitted transaction as
committed. Resource, concurrency and crash failures remain outside
the fixed execution assumptions. See [execution profiles](execution-profile.md).

### Clock readings in recorded writes

`SqliteSystem.runRecorded` uses the ordinary system step with the supplied
clock. When a recording has no reading, an empty UPDATE target can still
admit a clock in SET. This requires no RETURNING, subqueries or write
rules, and a filter without clock reads or fallible calls. The model
checks this separately for each possible state. The proof
`SqliteSystem.runRecorded_clock_independent` covers the entire step for
every clock assignment admitted by this test. Use `SqliteSystem.run`
when a clock must be supplied for every syntactic clock dependency.

For INSERT SELECT, the same proof covers a plain scan of one empty
table. The projection can read the clock. The filter cannot read it.
Any supporting subqueries must also be plain empty scans without clock
reads or nested queries. The test excludes aggregates, grouping, DISTINCT,
ordering, compound queries, limits, offsets, fallible calls, UPSERT clauses,
RETURNING and fixed expression cells. For example, an empty table still
produces a row for `SELECT count(*)`. Such a query can need a reading.
