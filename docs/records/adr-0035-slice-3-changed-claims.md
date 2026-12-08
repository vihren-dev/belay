# ADR 0035, slice 3 changed claims

This implementation record of 2026-12-06 lists the public laws and SQL fixtures
that changed when slice 3 enabled linked SELECT dispatch. It gives each change
and its witness for review under D6 and D13.

## Refusal laws

| Declaration | Old premise | New premise | Reason |
| --- | --- | --- | --- |
| `resolvedStepOutput_select_unready` and `Run.send_unready` | On known source rows, a nested call is fallible, block readiness refuses the query, or the block refuses an uncovered DISTINCT. | Dispatch refuses the statement. The clock and counter premises still apply. | A linked result can supply an answer in each case where the block had insufficient information. The old tests suffice when dispatch selects the block evaluator. |

For example, `SELECT x FROM (SELECT json_extract('1','$') AS x)` returns the integer 1
without reading a table. On a NOCASE text column containing 'a' and 'A',
`SELECT DISTINCT x FROM (SELECT x FROM t)` gives a permitted output with sample 'a'.
SQLite 3.51.0 returns 1 and 'a', respectively.

## A block result law that missed an error

| Declaration | Old premise and conclusion | New premise and conclusion | Reason |
| --- | --- | --- | --- |
| `Resolved.Query.outputOn_clean` | The source exists, the window binds, the block run reports no error, and the query has no permitted sample. The output equals the listed block results. | The same conclusion holds when dispatch also selects the block evaluator. | The block can miss an error from a derived source. |

For `CREATE TABLE u(x); INSERT INTO u VALUES (9223372036854775807),(1);`,
the query `SELECT x FROM (SELECT sum(x) AS x FROM u) UNION SELECT 1` satisfies
the old premises. The block result law gives the exact row 1. The old public
statement refuses the query. SQLite 3.51.0 and the linked statement both give
integer overflow before any row.

## Refusals that became answers

| Fixture | SQL | Stored customer IDs | SQLite 3.51.0 | New claim |
| --- | --- | --- | --- | --- |
| A17, derived window | `SELECT x.customer_id FROM (SELECT customer_id FROM orders LIMIT 1) x` | 1, 9, NULL | 1 | The public output has sample 1. Its predicate permits each stored ID as a singleton row. |

For `SELECT 1 FROM (SELECT x FROM t LIMIT 1)` on a NOCASE text column containing
'a' and 'b', SQLite 3.51.0 returns the row 1. The public derived-source fixture now
checks the permitted sample 1. Its nonempty sample also excludes an empty result.

On a view defined by `CREATE VIEW limited AS SELECT x FROM t LIMIT 1`, with
t containing (7,'a') and (8,'b'), SQLite returns 7 for `SELECT * FROM limited`.
The view fixture checks the permitted sample 7.

## Conservative refusals (D6, issue 528)

The previous mismatch rules for a failed window binding required error 20 when
the source was available, nested queries were plain and the source fault was
certain. The new rules retain that conclusion when dispatch selects the block
evaluator or reports a definite nested mismatch. This applies to
`resolvedStepOutput_select_mismatch` and `Run.query_mismatch`.

For `SELECT s FROM (SELECT sum(x) AS s FROM t) WHERE 1 LIMIT ?`, bind NULL
and store 9223372036854775807, −1 and 1 in the integer column x of t.
SQLite 3.51.0 reports datatype mismatch in both input orders. The model
certificate for the stored order ends in mismatch. Reversing the last two
inputs overflows the child, and the filtered parent ends in uncertainty.
The model refuses the statement.

The overflow rule has a second conservative case. For
`SELECT sum(u.x) FROM (SELECT sum(x) AS s FROM t) d CROSS JOIN u`,
store the maximum integer, −1 and 1 in t and the maximum integer and 1 in u.
SQLite reports integer overflow with either order of the last two t rows. The
block overflow test for the outer sum gives certain overflow. The linked sample
reaches this sum. When the alternate certificate overflows inside t first, the
join ends in uncertainty. The public output refuses both. This witnesses the
dispatch premise of `resolvedStepOutput_select_overflow` and
`Resolved.Query.outputOn_overflow`.

For the same three t rows, the query
`SELECT sum(x) FROM t HAVING sum(x)<0 UNION ALL SELECT abs(-9223372036854775808)`
reaches the right operand in stored order. SQLite reports integer overflow there.
Exchanging the last two inputs overflows the left sum first. The model endings are
a function failure and an aggregate overflow. The statement refuses under D6.

## Laws about the block evaluator

Here, “block dispatch” means that `Resolved.Query.nestedAnswer` gives no answer.
The statement then uses the block evaluator and its existing readiness checks.

| Declarations | Previous premise | Additional premise or replacement | Reason |
| --- | --- | --- | --- |
| `Resolved.Query.permittedOn_of_listableOn`, `permittedOn_of_listable`, `permittedOn_of_not_covered`, `permittedOn_of_plain`, `permittedOn_of_not_noneFails` | Block listing, coverage or readiness excludes a permitted sample. | Block dispatch. | The A17 window above now gives a permitted sample through its child. |
| `Output.ofStep_query` | The effect equals the block query effect. | The effect equals the dispatched query effect. | A failing child can determine the statement error. |
| `resolvedStepOutput_query_source`, `Resolved.Query.outputOn_isError`, `resolvedStepOutput_query_isError`, `Fails.iff_query` | The resolved source and block run determine the error. | Block dispatch. | The overflowing UNION above has a clean block run and a failing linked run. |
| `Resolved.Query.outputOn_hasRows`, `outputOn_hasNoRows`, `resolvedStepOutput_query_hasRows`, `resolvedStepOutput_query_hasNoRows`, `resolvedStepOutput_query_hasRows_of_clean_from`, `Holds.iff_query`, `Empty.iff_query` | The source, bound window and block tests determine row existence. | Block dispatch. | A derived failure can prevent the statement from returning its rows. |
| `Connection.SelectReady.of_phases`, `of_faultless`, `of_compound`, `resolvedStepOutput_not_isError_of_faultless`, `Run.query_returnsResult_faultless`, `Run.query_returnsResult_compound` | Fault, overflow, window and listing checks on the block establish readiness or characterize its result. | Block dispatch. | A query can ignore a failure inside its source when it applies those checks to the source rows alone. |
| `Resolved.Query.outputOn_mismatch`, `outputOn_overflow`, `outputOn_function`, `resolvedStepOutput_select_overflow` | The block tests select an error. | Block dispatch. | The linked evaluator accounts for the order in which the statement demands a derived source, a window and its operands. |

The raw error laws above use these witnesses. Each new refusal gives an unmodeled
query output and an unmodeled statement output. The nested positive cases are in
`Resolved.Query.outputOn_nested`.

| Old query output | Witness | SQLite 3.51.0 | New query output |
| --- | --- | --- | --- |
| Mismatch (20) | Filtered derived SUM with a NULL limit | Mismatch in both orders | Unmodeled for mismatch versus uncertain |
| Overflow (1) | SUM over the join with u | Overflow in both orders | Unmodeled for overflow versus uncertain |
| Function error (1) | Filtered SUM in a compound with malformed JSON | Malformed JSON or integer overflow | Unmodeled for function error versus overflow |

## Changed claims (D13, kind i)

Let `t(x INTEGER)` contain 9223372036854775807, −1 and 1. In stored order SQLite
3.51.0 returns the maximum integer for each of the following queries. If the last
two rows change places, each query ends in integer overflow. Dispatch refuses them.

| Reader | SQL |
| --- | --- |
| Projection | `SELECT d.customer_id FROM (SELECT sum(x) AS customer_id,count(*) AS amount FROM t) d` |
| Window | `SELECT * FROM (SELECT sum(x) FROM t) LIMIT 1` |
| Join | `SELECT d.v FROM (SELECT sum(x) AS v FROM t) d JOIN (SELECT 1) e ON 1` |
| Compound | `SELECT 0 WHERE 0 EXCEPT SELECT sum(x) FROM t UNION SELECT sum(x) FROM t` |

The block row-existence and faultless-result rules have the same witness with
`SELECT s FROM (SELECT sum(x) AS s FROM t)`. Adding `WHERE s<0` makes the
successful block result empty. The certificate that overflows the child gives
the filtered reader an uncertain ending. For the compound readiness and result
rules, `SELECT s FROM (SELECT sum(x) AS s FROM t) UNION SELECT 1` has successful
block operands and certain representatives. SQLite returns 1 and the maximum
integer in stored order and overflows when the last two inputs exchange places.
In each case the new dispatch refuses.

The projection fixture uses 7, −1 and 1 for its positive claim. Every aggregate
order then returns 7. On the original data the same fixture checks the refusal.

For the next query, store 1 and 2 in t and the maximum integer and 1 in u.

```sql
SELECT 1 FROM (SELECT group_concat(x) AS s FROM t) WHERE s='2,1'
UNION ALL SELECT sum(x) FROM u LIMIT ?;
```

With a limit of 1, the native scan order reaches the overflowing sum. The reverse
order returns one row containing 1. The two valid certificates end in overflow and
success, respectively. With a limit of 2, both native orders end in overflow. The
reverse scan emits a row before the error. The two model endings are overflow
before the first row and uncertainty. This second refusal is conservative under D6.


On the same t data, both `SELECT sum(x) FROM t HAVING sum(x)<0 UNION ALL SELECT
json_extract('bad','$')` and the form with UNION give a malformed JSON error in
SQLite in stored order. Exchanging the last two rows gives integer overflow.
The block run reports a function error on the original data. The valid linked runs
end in a function error and an aggregate overflow. Both statements now refuse.
These queries witness the dispatch premise of `Resolved.Query.outputOn_function`.

## Exact block results that became samples or refusals (issue 494)

The block evaluator read each nested result as one list. It gave one exact result
for an aggregate whose value depends on an order that SQLite does not fix.
Dispatch now gives such a statement to the linked answer and refuses it when the
link has no answer. Let `t(id, x)` contain (1,3), (2,1), (3,2) and (4,1).

| SQL | SQLite 3.51.0 | Before | Now |
| --- | --- | --- | --- |
| `SELECT group_concat(id) FROM (SELECT id,x FROM t ORDER BY x)` | 2,4,3,1 | Exact 2,4,3,1 | Sample; the check also accepts 4,2,3,1 |
| `SELECT group_concat(id) FROM (SELECT id FROM t)` | 1,2,3,4 | Exact 1,2,3,4 | Sample |
| `SELECT json_group_array(id) FROM (SELECT id FROM t)` | [1,2,3,4] | Exact [1,2,3,4] | Sample |
| `SELECT group_concat(a.id) FROM t a JOIN (SELECT id FROM t) b ON a.id=b.id` | 1,2,3,4 | Exact 1,2,3,4 | Unmodeled |

Adding `ORDER BY id` to the child of the JSON aggregate also gives a permitted output
with sample `[1,2,3,4]` (issue 542). In both queries, every valid child ranking supplies
the same bag of four integers. The JSON call succeeds on that bag. The parent listing
does not establish an exact aggregate value.

Store 1 and 2 in `t(x)`. For `SELECT sum(1) FROM (SELECT group_concat(x) AS s FROM t)`,
SQLite 3.51.0 returns 1. The block evaluator gave the exact result 1. Dispatch still refuses it.
The two concatenations give different bags, although both have one row.

## A NULL alternative that SQLite cannot return

Store 1 and 2 in `t(x)` and the maximum integer and 1 in `u(x)`.

```sql
SELECT 1 FROM (SELECT group_concat(x) FROM t)
UNION ALL SELECT sum(x) FROM u LIMIT 1;
```

SQLite returns 1. The sum over `u` can only overflow. The previous output was a
choice between a NULL row and 1. The NULL row was the placeholder of the failed
sum in the block evaluator. The statement and its two forms with `WHERE 1` and
`WHERE s=s` are now unmodeled.
