# Membership check: brute-force scripts

Created 2026-11-30. Audience: the team. Status: experiment, not part of the model or its checks.

## Question

The record [membership check](../../docs/records/membership-check-composability.md) asks how the
model can check that one given result of a query is permitted, without a list of all permitted
results, and whether the check composes across clauses and functions. These scripts back the rows
of the record that say "Tested: yes", and the corrections that cite them. The record gives the
script for each row.

## Scripts

`rules/` checks the rules of the record on small random cases. Each script compares a rule
(a compact description, a closed formula or a flow test) with the brute-force set of permitted
results, and stops with an `AssertionError` at the first difference. It prints counts of the
checked cases, and some print the smallest example of a set without a compact description.
`rules/common.py` has the shared helpers and checks nothing.

| Script | Checks | Run time |
| --- | --- | ---: |
| `r01_02_windows.py` | rules 1, 2: LIMIT and OFFSET, without and with ORDER BY, on a certain bag | 0.3 s |
| `r03_05_filter_map_union.py` | rules 3 to 5: WHERE, row map with flow membership, UNION ALL without and with a size constraint for each operand | 2.8 s |
| `r03_global_cex.py` | rule 3: search for a WHERE image without a plain description | 0.5 s |
| `r06_join_certain.py` | rule 6: join with a certain source, as blocks, with hidden rows as empty blocks; two hand instances | 1.1 s |
| `r07_join_two_choices.py` | rule 7: join of two choices; membership; the biclique equivalence | 2.2 s |
| `r08_limit_over_choice.py` | rule 8: LIMIT over a described set, as two descriptions | 0.4 s |
| `r09_10_distinct.py` | rules 9, 10: DISTINCT over a certain bag and over a chosen sub-bag | 1.1 s |
| `r11_aggregates.py` | rule 11: `count`, `min`, `max`, integer `sum`, GROUP BY with `count(*)` over one part of fixed size; `count` intervals over the plain family | 0.3 s |
| `r12_in_subquery.py` | rule 12: IN and NOT IN over a chosen sub-bag, with NULLs | 0.2 s |
| `r13_14_scalar_exists.py` | rules 13, 14: scalar subquery picks (any row, or the first tie group), picks shared by equal outer rows, EXISTS | 0.3 s |
| `r15_orderby_limit_choice.py` | rule 15: ORDER BY … LIMIT over a chosen sub-bag, with hidden rows and NULL keys | 0.9 s |
| `r16_certainty.py` | rule 16: the tests for "one permitted result" | 0.4 s |
| `r17_set_ops.py` | rule 17: INTERSECT and EXCEPT over chosen sub-bags | 0.8 s |
| `r18_decoders.py` | rule 18: reading the arrangement from the value of a JSON group aggregate and of `group_concat` | 9.0 s |
| `r18_nulls_subtype.py` | rule 18 with NULL operands, NULL labels, empty and all-NULL groups, and the JSON subtype; TEXT and NULL values only | 2.2 s |

`functions/` has the order effects of `sum` and the native probes.

| File | Shows | Run time |
| --- | --- | ---: |
| `kbn.py` | a port of SQLite's `sum` (as `Summation.lean`); three doubles, and two large integers with a double, whose sum depends on the order | 1 s |
| `search2.py`, `search3.py` | three or four doubles whose sum depends on the order | 10 s, 50 s |
| `search4.py` | two values whose sum depends on the order; the pairs found have an integer of magnitude at least 2^52 | 1 s |
| `search5.py` | no pair of two doubles, and no pair of an integer below 2^52 and a double, whose sum depends on the order, in the searched cases | 21 s |
| `search6.py` | no list of two or three integers below 2^52 and one double (three or four values) whose sum depends on the order, in the searched cases | 21 s |
| `search7.py` | `total` over MAX_INT, 1, -1 is 2^63 in every order; no list of two to four integers whose `total` depends on the order, in the searched cases (lists with an order that overflows included) | 4 s |
| `search8.py` | `total` over 2 to 200 integers of the 64-bit range is the double nearest to the exact sum in every tried order (60,000 lists, 1.6 million orders with an overflow) | 67 s |
| `search9.py` | `total` over five lists of 4.7 to 8.4 million integers is the same in three orders: large values around the small ones, large values cancelled first, small values first | 74 s |
| `p1.sql`, `p2.sql` | `sum`, `total` and `avg` in two insertion orders on native SQLite | under 1 s |
| `p3.sql`, `p4.sql` | `group_concat` separators, `min` and `max` with and without an index, the JSON aggregates | under 1 s |

A search that finds nothing does not show that no case exists.

## How to run

Run each Python script from its directory with the Python of the development shell, for example
`cd experiments/membership-check/rules && python3 -I r01_02_windows.py`. The scripts use only the
Python standard library, fixed seeds and a fixed order of iteration, so each run prints the same
output. An exit code of 0 means that every check passed.

Run each probe with the SQLite shell of the development shell (3.51.0), for example
`cd experiments/membership-check/functions && sqlite3 :memory: < p1.sql`. `p1.sql` and `p4.sql`
have queries that end with an error on purpose, which their headers name; for these two probes
the shell exits with code 1.

The run times are from one local run. The results are local runs, not evidence in the sense of
ADR 0011. No test suite and no CI job runs these scripts.
