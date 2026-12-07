# ADR 0035, slice 4 changed claims

This implementation record of 2026-12-07 compares public outputs for the slice 4
dispatch under review. The final table records three refusals that block the switch.

## A scalar read in the deciding aggregate

Create the table and insert the rows in this order.

```sql
CREATE TABLE t(x TEXT COLLATE NOCASE, g INTEGER);
INSERT INTO t VALUES ('a',1),('A',2);
```

Resolve `SELECT DISTINCT x FROM t GROUP BY 1,g`. Set the deciding aggregate to
`some (.max (.subquery 0) .binary)`. Supply one body, `SELECT 1 LIMIT ?`, and
leave the parameter list empty. This constructs a resolved library input. The
outer SQL alone does not produce that deciding aggregate.

Slice 3 gives a permitted sample with the row 'a'. The slice 4 dispatch under
review gives an unmodeled output. The expression meaning requires a ranking for
the scalar body. Its LIMIT cannot bind. The kernel fixture
`ExpressionMeaningCases.decidingOnly_has_no_ranking` proves that every ranking
is excluded for any database and any context with empty bindings. SQLite 3.51.0
returns 'a' for the outer SQL alone and reports datatype mismatch (20) for the
scalar body alone.

The following SQL keeps the deciding operand in the aggregate list and in the
sort key that resolution produces.

```sql
SELECT DISTINCT x FROM (
  SELECT x FROM t GROUP BY 1,g ORDER BY max(0 AND (SELECT 1 LIMIT ?))
);
```

With the same rows and no binding, SQLite returns 'a'. Both the slice 3 public
runner and the slice 4 runner under review give an unmodeled output.

## Aggregate input order in a scalar or existence test

Create `t(x INTEGER)` and insert 9223372036854775807, −1 and 1, in that order.
For the second run, insert 9223372036854775807, 1 and −1 instead. MAX in the
table denotes the integer 9223372036854775807. The public outputs in the last
two columns are for the first insertion order.

| SQL | SQLite, first order | SQLite, second order | Slice 3 | Slice 4 under review |
| --- | --- | --- | --- | --- |
| `SELECT (SELECT sum(x) FROM t)` | MAX | integer overflow | exact MAX | unmodeled |
| `SELECT (SELECT sum(x) FROM t) LIMIT 0` | no rows | no rows | exact empty | unmodeled |
| `SELECT EXISTS(SELECT sum(x) FROM t)` | 1 | integer overflow | exact 1 | unmodeled |

In the second order both runners give an unmodeled output for all three queries.
SQLite skips the scalar read under LIMIT 0 in both orders. The trial
dispatcher tests the inner sum and gives an unmodeled output in both orders.

## A varying scalar in a WHERE predicate

Use `CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);`. SQLite
3.51.0 reads the integers in insertion order. With
`PRAGMA reverse_unordered_selects=ON`, it reads them in reverse order.

| SQL | SQLite, default | SQLite, reversed | Slice 3 | Slice 4 under review |
| --- | --- | --- | --- | --- |
| `SELECT (SELECT group_concat(x) FROM t)` | '1,2' | '2,1' | exact '1,2' | permitted '1,2' |
| `SELECT 1 WHERE (SELECT group_concat(x) FROM t)='1,2'` | 1 | no rows | exact 1 | permitted 1 |
| `SELECT 1 WHERE (SELECT group_concat(x) FROM t)='never'` | no rows | no rows | exact empty | permitted empty |

The two predicates read the same scalar. Its two possible values exhaust the
permutations of these two input rows. Both fail the comparison to 'never'.
The working dispatcher applies the single-ranking test at the scalar body for
both predicates. Under decision 15, the permitted empty sample in the last row
weakens the claim even though the final rows are fixed.

## Aggregate input order in the outer query

Use `CREATE TABLE t(g INTEGER,v INTEGER);` and insert (1,9), (1,3), (2,5),
and (2,4), in that order. The first query uses
`PRAGMA reverse_unordered_selects=ON` for its second run. The second query
starts with the original setup and adds `CREATE INDEX tv ON t(v)` for its
second run.

| SQL | SQLite, first run | SQLite, second run | Slice 3 | Slice 4 under review |
| --- | --- | --- | --- | --- |
| `SELECT group_concat(v) FROM t WHERE EXISTS(SELECT 1)` | '9,3,5,4' | '4,5,3,9' | exact '9,3,5,4' | permitted '9,3,5,4' |
| `SELECT group_concat(v),(SELECT 1) FROM t GROUP BY 2` | ('9,3,5,4',1) | ('3,4,5,9',1) | exact ('9,3,5,4',1) | permitted ('9,3,5,4',1) |

The expression read is fixed in each query. The outer aggregate observes
the order in which it receives the rows.

## Refusals outside the accepted classes

Use the same two integer rows, 1 and 2, in table t(x INTEGER). Each query
below has two native results on those rows. The slice 3 public output is exact
in each case. The trial switch refuses all three queries.

| SQL | SQLite 3.51.0, default | SQLite, alternate scan | Slice 3 | Trial switch |
| --- | --- | --- | --- | --- |
| `SELECT (SELECT group_concat(x) FROM t HAVING count(*)>0)` | '1,2' | '2,1' | exact '1,2' | unmodeled |
| `SELECT (SELECT group_concat(x) FROM t GROUP BY x>0)` | '1,2' | '2,1' | exact '1,2' | unmodeled |
| `SELECT sum(x) FROM t WHERE (SELECT group_concat(x) FROM t)='1,2'` | 3 | NULL | exact 3 | unmodeled |

For the first and third rows, set `PRAGMA reverse_unordered_selects=ON`.
For the second row, create `CREATE INDEX by_group ON t((x>0), x DESC)` on
the original setup. SQLite uses this covering index to read the single group.

The trial admission test for a varying scalar aggregate requires an empty
GROUP BY and no HAVING. This excludes the first two samples. In the third
query, the outer sum prevents the total-leaf readiness test from returning
a definite success. The two integers sum to 3 in either order. The filter
can instead discard both rows, in which case SQLite returns one NULL row.
These observations concern SQL-reachable queries with successful native
endings. A decision on the three refusals is pending.
