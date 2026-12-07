# ADR 0035, slice 4 changed claims

This implementation record of 2026-12-07 compares public outputs for the slice 4
dispatch. Each native comparison uses SQLite 3.51.0.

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

Slice 3 gives a permitted sample with the row 'a'. The slice 4 dispatch gives
an unmodeled output. The expression meaning requires a ranking for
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
runner and the slice 4 runner give an unmodeled output.

## Aggregate input order in a scalar or existence test

Create `t(x INTEGER)` and insert 9223372036854775807, −1 and 1, in that order.
For the second run, insert 9223372036854775807, 1 and −1 instead. MAX in the
table denotes the integer 9223372036854775807. The public outputs in the last
two columns are for the first insertion order.

| SQL | SQLite, first order | SQLite, second order | Slice 3 | Slice 4 |
| --- | --- | --- | --- | --- |
| `SELECT (SELECT sum(x) FROM t)` | MAX | integer overflow | exact MAX | unmodeled |
| `SELECT (SELECT sum(x) FROM t) LIMIT 0` | no rows | no rows | exact empty | unmodeled |
| `SELECT EXISTS(SELECT sum(x) FROM t)` | 1 | integer overflow | exact 1 | unmodeled |

In the second order both runners give an unmodeled output for all three queries.
SQLite skips the scalar read under LIMIT 0 in both orders. The slice 4
dispatcher tests the inner sum and gives an unmodeled output in both orders.

## A varying scalar in a WHERE predicate

Use `CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);`. SQLite
3.51.0 reads the integers in insertion order. With
`PRAGMA reverse_unordered_selects=ON`, it reads them in reverse order.

| SQL | SQLite, default | SQLite, reversed | Slice 3 | Slice 4 |
| --- | --- | --- | --- | --- |
| `SELECT (SELECT group_concat(x) FROM t)` | '1,2' | '2,1' | exact '1,2' | permitted '1,2' |
| `SELECT 1 WHERE (SELECT group_concat(x) FROM t)='1,2'` | 1 | no rows | exact 1 | permitted 1 |
| `SELECT 1 WHERE (SELECT group_concat(x) FROM t)='never'` | no rows | no rows | exact empty | permitted empty |

The two predicates read the same scalar. Its two possible values exhaust the
permutations of these two input rows. Both fail the comparison to 'never'.
The slice 4 dispatcher applies the single-ranking test at the scalar body for
both predicates. In the last row, the permitted empty sample weakens the old
exact claim even though the final rows are fixed.

## Aggregate input order in the outer query

Use `CREATE TABLE t(g INTEGER,v INTEGER);` and insert (1,9), (1,3), (2,5),
and (2,4), in that order. The first query uses
`PRAGMA reverse_unordered_selects=ON` for its second run. The second query
starts with the original setup and adds `CREATE INDEX tv ON t(v)` for its
second run.

| SQL | SQLite, first run | SQLite, second run | Slice 3 | Slice 4 |
| --- | --- | --- | --- | --- |
| `SELECT group_concat(v) FROM t WHERE EXISTS(SELECT 1)` | '9,3,5,4' | '4,5,3,9' | exact '9,3,5,4' | permitted '9,3,5,4' |
| `SELECT group_concat(v),(SELECT 1) FROM t GROUP BY 2` | ('9,3,5,4',1) | ('3,4,5,9',1) | exact ('9,3,5,4',1) | permitted ('9,3,5,4',1) |

The expression read is fixed in each query. The outer aggregate observes
the order in which it receives the rows.

## Aggregate reads with insufficient sample coverage

Use the same two integer rows, 1 and 2, in table t(x INTEGER). Each query
below has two native results on those rows. The slice 3 public output is exact
in each case. Slice 4 refuses all three queries.

| SQL | SQLite 3.51.0, default | SQLite, alternate scan | Slice 3 | Slice 4 |
| --- | --- | --- | --- | --- |
| `SELECT (SELECT group_concat(x) FROM t HAVING count(*)>0)` | '1,2' | '2,1' | exact '1,2' | unmodeled |
| `SELECT (SELECT group_concat(x) FROM t GROUP BY x>0)` | '1,2' | '2,1' | exact '1,2' | unmodeled |
| `SELECT sum(x) FROM t WHERE (SELECT group_concat(x) FROM t)='1,2'` | 3 | NULL | exact 3 | unmodeled |

For the first and third rows, set `PRAGMA reverse_unordered_selects=ON`.
For the second row, create `CREATE INDEX by_group ON t((x>0), x DESC)` on
the original setup. SQLite uses this covering index to read the single group.

The slice 4 admission test for a varying scalar aggregate requires an empty
GROUP BY and no HAVING. This excludes the first two samples. In the third
query, the outer sum prevents the total-leaf readiness test from returning
a definite success. The two integers sum to 3 in either order. The filter
can instead discard both rows, in which case SQLite returns one NULL row.
Both coverage gaps leave the public output unmodeled.

## A scalar predicate can change an overflow into a successful result

Run the setup once. Run the SELECT in the default configuration, then set
`PRAGMA reverse_unordered_selects=ON` on the same connection and repeat it.

```sql
CREATE TABLE t(x INTEGER);
INSERT INTO t VALUES (1),(2);
CREATE TABLE u(x INTEGER);
INSERT INTO u VALUES (9223372036854775807),(1);
SELECT sum(x) FROM u WHERE (SELECT group_concat(x) FROM t)='1,2';
```

| Scan order | SQLite 3.51.0 | Slice 3 public output | Slice 4 public output |
| --- | --- | --- | --- |
| Default | integer overflow, primary code 1 | error 1 | unmodeled |
| Reversed | one NULL row | error 1 | unmodeled |

The model columns report the public answer on the same stored rows. In the
default scan order the predicate keeps both rows of u. Their sum overflows.
The reversed scan produces '2,1', so the predicate drops both rows.
SQLite returns NULL for the empty aggregate input. The scalar changes with the scan order. The dispatcher therefore checks for a
permitted sample. Root readiness cannot establish success for the aggregate.

## A skipped term of UNION ALL

On an empty database with no binding, run
`SELECT 7 UNION ALL SELECT (SELECT 1 LIMIT ?) LIMIT 1`.
SQLite returns 7. The first term fills the outer limit. Slice 3 listed both
7 and NULL. The expression dispatcher gives an unmodeled output because the
unbound inner limit prevents the total-read check from establishing success.

With one row, 1, in u(x), this query also returns 7 in SQLite with no binding.

```sql
SELECT 7 UNION ALL
SELECT count((SELECT 1 LIMIT ?)) FROM u a, u b
WHERE json_valid('0') HAVING 0 LIMIT 1;
```

Slice 3 gave the exact row 7. The switch gives an unmodeled output. The
read-success check includes the scalar inside the rejected aggregate group.

A scalar can also read a derived aggregate. On the two insertion orders of the
mixed sum above, `SELECT (SELECT s FROM (SELECT sum(x) AS s FROM t))` returns
MAX and integer overflow, respectively, in SQLite. On the first order slice 3
gave exact MAX. The switch gives an unmodeled output. The total-read check
requires an expression body without structural children.

## Frozen controls with a permitted sample

* In v59, table t has columns (id INTEGER PRIMARY KEY, c TEXT COLLATE NOCASE,
  r TEXT COLLATE RTRIM, n, g INTEGER). Its rows are (1,'acme','x',1,1),
  (2,'ACME','x ',1.0,1), (3,'beta','y',2,2), (4,'Beta','y  ',2.0,2),
  (5,'a','z',3,3) and (6,'A','z',3,3).
  `SELECT DISTINCT c,(SELECT 1) FROM t` was unmodeled. Slice 4 permits the
  bag ('acme',1), ('beta',1), ('a',1). SQLite returns those rows in stored
  order. With `CREATE INDEX ix ON t(c COLLATE NOCASE,c COLLATE BINARY)`,
  SQLite returns ('A',1), ('ACME',1), ('Beta',1).
* In v60, t(x TEXT COLLATE NOCASE) contains 'a' and 'A'.
  `SELECT (SELECT DISTINCT x FROM t)` was unmodeled. Slice 4 permits the
  sample 'a'. SQLite returns 'a' on the table scan and 'A' with
  `CREATE INDEX ix ON t(x COLLATE NOCASE,x COLLATE BINARY)`.

## A successful call inside EXISTS

Create t(x INTEGER) and insert −5 and 1. SQLite returns one row containing 1
for `SELECT 1 WHERE EXISTS(SELECT 1 FROM t WHERE abs(x)=1)`. The 1 matches
and both calls to abs succeed. Slice 3 gives an unmodeled output. Slice 4
gives a permitted sample containing 1. The former `abs_exists_unmodeled` fixture claimed refusal on every table.
The `abs_exists_sample` fixture checks the permitted constructor and its row
on this table. The fixture with the smallest integer still checks refusal.

## Public laws in slice 4

| Declaration | Change in scope or conclusion |
| --- | --- |
| `Query.meaning`, `Query.permittedOn_sound` | On a selected expression root the public meaning uses the root's shared reads. Every returned permitted sample has a witness in that meaning. |
| `Query.meaning_iff`, `Query.meaning_of_noneFails`, `Query.mem_possibleResults_iff_meaning`, `LinkedRoot.queryMeaning_iff` | The conclusions about the block or structural meaning require dispatch to select that meaning. |
| `runScriptPermits_of_check`, `runScriptPermits_of_expressionCheck` | The structural certificate rule requires the structural branch. A checked expression certificate on the expression branch gives a permitted canonical ranking when its reads succeed. |
| `Query.nestedAnswer_nil` | An empty body list gives block dispatch in a context with empty inherited aggregate slots. The ordinary statement context has empty slots. |
| `Query.nestedAnswer_agrees`, `Query.possibleOn_agrees`, `Query.permittedOn_agrees` | Agreement on all sources of the query and each body still suffices for both database origins. |
| `whereOne_claims`, `customersWhere_returns` | Both fixtures cover block dispatch without readers and plain scans. The WHERE fixture also covers count observations independent of the representative row. The old unconditional fixtures can claim exact rows for a varying scalar. |
| `resolvedStepOutput_select_mustFail`, `Run.send_mustFail` | A linked expression root must keep the raw error. For a statement without readers this premise holds without a check. |
| `derived_returns` | The structural proof applies when the expression dispatcher selects no root. Its derived table, CTE and view callers satisfy this condition. |
| `whereCount_claims`, `noDuplicateKeys_claims` | The count and grouped existence fixtures require a body without additional expression reads. Their concrete callers use column or parameter predicates. |
| `resolvedStepOutput_oneTable_rows`, `resolvedStepOutput_oneTable_congr` | Each one-table query must keep its raw result through dispatch. The IN and EXISTS equivalence laws discharge that premise on plain scans. |

## Scalar and membership reads of sorted literal terms

The first two statements use an empty database. For the correlated statements,
create `o(g INTEGER)` and insert 1, 2 and 1 in that order. The derived source
returns (9,1) and (3,1) in written term order. Both rows have sort key 1.

| SQL | SQLite rows | Previous output | New permitted sample |
| --- | --- | --- | --- |
| `SELECT (SELECT v FROM (SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1) ORDER BY k)` | (9) | unmodeled | (9) |
| `SELECT 3 IN (SELECT v FROM (SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1) ORDER BY k LIMIT 1)` | (0) | unmodeled | (0) |
| `SELECT o.g,(SELECT v FROM (SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1) WHERE k=o.g ORDER BY k) FROM o` | (1,9), (2,NULL), (1,9) | unmodeled | (1,9), (2,NULL), (1,9) |
| `SELECT o.g,3 IN (SELECT v FROM (SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1) WHERE k=o.g ORDER BY k LIMIT 1) FROM o` | (1,0), (2,0), (1,0) | unmodeled | (1,0), (2,0), (1,0) |

## Listed results in a linked answer

| Law | Previous statement | New statement | Reason |
| --- | --- | --- | --- |
| `Resolved.Query.outputOn_nested` | A linked answer with ranking `r` gives `Output.rows r.canon`. | A linked answer with rankings `rs` gives `Output.ofResults rs`. | The payload carries a list. A structural answer supplies the singleton containing its canonical ranking. |
| `Resolved.ExpressionRoot.meaning_of_answer` | If the dispatcher returns an unlisted sample, the meaning permits the sample ranking. | For any listing tag, if the dispatcher returns a sample, the meaning permits the sample ranking. | Sample validity holds independently of the listing. |

## Independent scalar concatenation

With the integers 1 and 2 in scan order, the following statements have exact
listings. The concatenation can read either permutation of the two rows.

| Statement in `ExpressionDispatchCases` | Previous output | New output |
| --- | --- | --- |
| `SELECT (SELECT group_concat(x) FROM t)` | Permitted '1,2' | One of '1,2' and '2,1' |
| `SELECT 1 WHERE (SELECT group_concat(x) FROM t)='1,2'` | Permitted 1 | One of no rows and 1 |
| `SELECT 1 WHERE (SELECT group_concat(x) FROM t)='never'` | Permitted no rows | Exact empty rows |

## Independent scalar with a fixed body ranking

The independent scalar on the sorted literal terms previously gave a permitted sample of 9.
It now gives an exact list containing 3 and 9. Both terms belong to the first tie group.
The public scalar expectation in `ExpressionDispatchCases` now checks this stronger output.

`Occurrences.onlyRankings`, `Occurrences.meanings_of_onlyRankings` and
`Occurrences.onlyRankings_agrees` previously used one context for the entire forest.
They now also accept a context stack. Expression bodies use a different context at each
structural depth. `ExpressionRoot.independent_reads_iff` previously required a
height-zero descriptor and a singleton stack. It now applies whenever the descriptor fits in the supplied stack.

## Correlated scalar with a fixed body ranking

On outer keys 1, 2 and 1, the correlated scalar on the sorted literal terms
previously gave the permitted sample (1,9), (2,NULL), (1,9). Its public expectation
now checks that bag and the bag (1,3), (2,NULL), (1,3) as an exact list.
The two occurrences of 1 share the selected head. The mixed-bag certificate check
retains its statement.

`ExpressionRoot.listings_agree` previously required agreement on the descriptor sources.
It now also requires agreement on the root sources because the listing reads the outer table.
The callers `Query.nestedAnswer_agrees`, `Query.possibleOn_agrees` and
`Query.permittedOn_agrees` already assume both conditions.
The thirteen-key fallback expectation now also checks two admitted arrangements per key.
Their product exceeds the budget before the lister constructs the assignments.
On two of those keys, the same statement lists all four combinations.

## Correlated membership with a window through a tie

On outer keys 1, 2 and 1, the correlated cut membership on the sorted literal
terms previously gave the permitted sample (1,0), (2,0), (1,0). Its public
expectation now checks that bag and the bag (1,1), (2,0), (1,1) as an exact list.
The one-row window can keep 9 or 3 for key 1. Key 2 has an empty input in both
results. The alternate-certificate and mixed-bag checks retain their statements.
