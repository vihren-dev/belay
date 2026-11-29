# Realizability by steering: native part (B)

This directory tests, on three pinned native SQLite builds, the claim: **on a
rearranged rowid table without indexes, SQLite returns exactly the output of
the simple list evaluator** (read the rows in rowid order, keep the rows that
pass WHERE, stable sort by ORDER BY, apply OFFSET and LIMIT). It also checks
that the native outputs over all stored orders equal the bag meaning, lists
known slack sources, tries index steering for tables whose stored order is
data, and checks what an existing index does.

Files: `steer.py` (entry point and report), `sqlite_cli.py` (shell driver),
`reference.py` (list evaluator and bag meaning), `fragment.py` (tables and
shapes), `fragment_run.py` (items 1 and 2), `extra_checks.py` (hand probe,
large sort), `slack.py` (item 3), `steering.py` (item 4), `indexed.py`
(item 5). Re-run: `cd experiments/realizable-results/native && python3 steer.py`.
The rows are inserted in their original order with an explicit rowid, so the
rowid alone sets the stored order. Values: one type per column (INTEGER and
NULL in x, k, g; TEXT and NULL in the NOCASE column c); mixed-type columns were
not tested.

## Findings

1. **Claim B holds in every tested case.** 18 shapes, 870 exhaustive cases
   (every stored order of tables of 3, 4, 5 and 6 rows) and 800 seeded random
   cases (10-row tables) per shape and version: 0 mismatches with the list
   evaluator on 3.46.0, 3.51.0 and 3.53.4. This includes:
   - ties under ORDER BY, ASC and DESC, with and without LIMIT/OFFSET: tie
     rows come out in stored order, and `LIMIT 1` takes the first stored;
   - `SELECT DISTINCT c` with `COLLATE NOCASE`: the first occurrence in
     stored order stays, in first-occurrence order;
   - `group_concat(x)`: stored order; over `(SELECT x FROM t ORDER BY k)`:
     the stable sort of the stored order;
   - nested FROM subqueries with LIMIT, OFFSET, WHERE and an outer ORDER BY:
     the evaluator fed with the inner list;
   - `SELECT g, x FROM t GROUP BY g` and `SELECT g, x, count(*) ... GROUP BY g`:
     groups in g order, the bare x is from the **first** row of the group in
     stored order (870/870); the "last row" variant matches 0/870. The bare
     value is a function of the stored order.
   - The large sort (100 000 rows, 4 keys, seeded order) is stable for ASC and
     DESC with default settings, `cache_size=5`, and `cache_size=5` with
     `threads=4`. Whether the sorter actually wrote and merged several runs
     was not checked.
2. **Realized set = bag meaning** for all 16 scan, filter, window, order,
   DISTINCT, group_concat and nested shapes, on all four tables, in all three
   versions; the bag meaning computed from its definition also equals the set
   of evaluator outputs over all stored orders. Two differences, both from the
   choice of permitted set, not from the evaluator:
   - `GROUP BY g` without ORDER BY: a meaning that lets the groups come in any
     order permits 42 outputs, 21 are realized (groups always come in g
     order); with groups in g order, permitted = realized = 21.
   - `group_concat` over an ordered subquery: if the subquery order is kept as
     a ranked input, permitted = realized = 16; if it is forgotten, 744 are
     permitted and 16 realized.
3. **Slack sources** (the same in all versions):
   - `SELECT * FROM a, b LIMIT 2` (3x3 rows): 18 of 72 realized; every
     realized pair shares the outer row; `1,10` then `2,10` is never realized.
   - `SELECT k FROM g GROUP BY k LIMIT 1` (keys 1,2,2,3): only `1` (smallest)
     is realized; with an index on `k DESC` only `3`; `2` is never realized.
   - `SELECT * FROM (SELECT * FROM a ORDER BY v)`: only the sorted order (1 of 6).
   - `SELECT * FROM (SELECT v FROM a ORDER BY v), b`: 36 of 9! arrangements;
     only 6 of the 36 have v sorted, so SQLite drops the subquery ORDER BY
     here and follows the stored order of a (outer) and b (inner).
4. **Steering by index** for tables whose stored order is data (same in all
   versions; n = 3 and 4, all n! targets):
   - rowid table `p(id INTEGER PRIMARY KEY, x)` plus `s` and an index on
     `(s, x)`: only the identity target (1/6, 1/24); `ANALYZE` does not change
     it; the plan stays `SCAN p`.
   - adding a padding column makes SQLite scan the covering index and realizes
     every target (6/6, 24/24), also for `LIMIT 1`. **A declared padding column
     holding NULL works the same as `zeroblob(2000)`**: the planner reacts to
     the declared columns, not to the stored size.
   - `WITHOUT ROWID`: the index on `(s, x)` alone realizes every target.
   - `PRAGMA reverse_unordered_selects` reverses whichever scan is used: on a
     table scan it realizes only the reversed identity; with the covering
     index the output is the reverse of the target for every target (6/6,
     24/24), so all n! orders are still reached.
5. **An index changes the order of ties, so claim B needs index-free tables**
   (same in all versions):
   - index on `(k)`: ASC shapes still match the evaluator 870/870, but
     `ORDER BY k DESC` matches 0/870 and `ORDER BY k DESC LIMIT 1` 6/870:
     SQLite scans the index backwards, so ties come in reverse stored order.
     The realized sets still equal the bag meaning.
   - index on `(k, x)` or `(k, x DESC)`: ties come in x order (or x DESC),
     the evaluator matches 127 to 507 of 870, and the realized sets shrink
     (for `ORDER BY k`: 4 of 20 permitted outputs over the four tables).
   - the variant evaluator "index order" (sort by the index columns, ties by
     rowid, reverse for DESC, then WHERE and window) matches 870/870 in every
     configuration of item 5.
6. **No differences between 3.46.0, 3.51.0 and 3.53.4** in any item.

Minimal reproductions of the item 5 mismatches (one statement per line):

```sql
CREATE TABLE t(x INTEGER, k INTEGER);
CREATE INDEX t_k ON t(k);
INSERT INTO t(rowid, x, k) VALUES (1, 5, 0), (2, 6, 0), (3, 7, 1);
SELECT x FROM t ORDER BY k DESC;
-- native 7,6,5; list evaluator 7,5,6
```

```sql
CREATE TABLE t(x INTEGER, k INTEGER);
CREATE INDEX t_k_x ON t(k, x);
INSERT INTO t(rowid, x, k) VALUES (1, 6, 0), (2, 5, 0), (3, 7, 1);
SELECT x FROM t ORDER BY k;
-- native 5,6,7; list evaluator 6,5,7
```

## Native run

Command: `python3 steer.py` (in this directory)

Binaries:

- 3.46.0: `/nix/store/02lh3r78q4m3wbp1z5kh9fjdi9w5ym8d-belay-sqlite-native-3.46.0`
- 3.51.0: `/nix/store/dcbr80izkyhq2qkbljy4vfa0ga6ci80n-belay-sqlite-native-3.51.0`
- 3.53.4: `/nix/store/rykcwmyfrfp9gf8l5df818pwi8ab50fc-belay-sqlite-native-3.53.4`

### Hand probe and large sort

`SELECT x FROM (SELECT x FROM d LIMIT 5) WHERE x > 0` with d stored as 2,0,4,0,0,1,3,5,0,0: ['2', '4']

Large sort: 100000 rows, k in 0..3, seeded random stored order; native ORDER BY k / k DESC equals the stable sort of the stored order:

| setting | 3.46.0 | 3.51.0 | 3.53.4 |
|---|---|---|---|
| defaults | asc True, desc True | asc True, desc True | asc True, desc True |
| cache_size=5 | asc True, desc True | asc True, desc True | asc True, desc True |
| cache_size=5, threads=4 | asc True, desc True | asc True, desc True | asc True, desc True |

### Item 1: exact agreement with the list evaluator

Tables (x, k, g, c): {'A3': [Row(x=5, k=0, g=1, c='x'), Row(x=6, k=0, g=1, c='X'), Row(x=7, k=1, g=2, c='y')], 'B4': [Row(x=1, k=1, g=1, c='a'), Row(x=2, k=1, g=1, c='A'), Row(x=3, k=None, g=2, c='b'), Row(x=None, k=1, g=2, c='a')], 'C5': [Row(x=1, k=2, g=1, c='a'), Row(x=2, k=1, g=2, c='A'), Row(x=2, k=2, g=1, c='b'), Row(x=3, k=1, g=2, c='B'), Row(x=None, k=None, g=1, c=None)], 'D6': [Row(x=1, k=1, g=1, c='a'), Row(x=2, k=2, g=2, c='b'), Row(x=3, k=1, g=1, c='A'), Row(x=4, k=2, g=2, c='B'), Row(x=5, k=None, g=1, c='a'), Row(x=6, k=None, g=2, c=None)]}

Exhaustive: every stored order of A3, B4, C5, D6 (6+24+120+720 = 870 cases per shape).

Cells: exhaustive matches/cases, sampled matches/cases (20 seeded random tables of 10 rows, 40 random stored orders each, seed 20261129).

| shape | SQL | 3.46.0 | 3.51.0 | 3.53.4 |
|---|---|---|---|---|
| scan | `SELECT x FROM t` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| where | `SELECT x FROM t WHERE x > 1` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| limit | `SELECT x FROM t LIMIT 2` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| limit-offset | `SELECT x FROM t LIMIT 2 OFFSET 1` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| order | `SELECT x FROM t ORDER BY k` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| order-desc | `SELECT x FROM t ORDER BY k DESC` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| order-limit1 | `SELECT x FROM t ORDER BY k LIMIT 1` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| order-desc-limit1 | `SELECT x FROM t ORDER BY k DESC LIMIT 1` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| order-window | `SELECT x FROM t ORDER BY k LIMIT 2 OFFSET 1` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| where-order-limit | `SELECT x FROM t WHERE x > 1 ORDER BY k LIMIT 1` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| distinct-nocase | `SELECT DISTINCT c FROM t` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| group-concat | `SELECT group_concat(x) FROM t` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| group-concat-sub-order | `SELECT group_concat(x) FROM (SELECT x FROM t ORDER BY k)` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| nested-limit-limit | `SELECT x FROM (SELECT x FROM t LIMIT 3) LIMIT 2` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| nested-limit-where | `SELECT x FROM (SELECT x FROM t LIMIT 3) WHERE x > 1` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| nested-window-order | `SELECT x FROM (SELECT x, k FROM t WHERE x > 0 LIMIT 2 OFFSET 1) ORDER BY k LIMIT 1` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| group-bare | `SELECT g, x FROM t GROUP BY g` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |
| group-bare-count | `SELECT g, x, count(*) FROM t GROUP BY g` | 870/870, 800/800 | 870/870, 800/800 | 870/870, 800/800 |

Mismatches of the evaluator, and variant evaluators:

- variant `last row of group`, 3.46.0 group-bare: 0/870 match; first: A3 stored (0, 1, 2): native ['1,5', '2,7'], evaluator ['1,6', '2,7']
- variant `last row of group`, 3.51.0 group-bare: 0/870 match; first: A3 stored (0, 1, 2): native ['1,5', '2,7'], evaluator ['1,6', '2,7']
- variant `last row of group`, 3.53.4 group-bare: 0/870 match; first: A3 stored (0, 1, 2): native ['1,5', '2,7'], evaluator ['1,6', '2,7']
- variant `last row of group`, 3.46.0 group-bare-count: 0/870 match; first: A3 stored (0, 1, 2): native ['1,5,2', '2,7,1'], evaluator ['1,6,2', '2,7,1']
- variant `last row of group`, 3.51.0 group-bare-count: 0/870 match; first: A3 stored (0, 1, 2): native ['1,5,2', '2,7,1'], evaluator ['1,6,2', '2,7,1']
- variant `last row of group`, 3.53.4 group-bare-count: 0/870 match; first: A3 stored (0, 1, 2): native ['1,5,2', '2,7,1'], evaluator ['1,6,2', '2,7,1']

## Item 2: realized set over all stored orders versus the bag meaning

Sizes are summed over the four tables. `perm` = bag meaning from its definition, `eval` = evaluator outputs over all stored orders, `native` = native outputs over all stored orders (same for every version unless marked). `tables equal` = tables where native = perm.

| shape | permitted set | perm | eval | tables perm = eval | native | tables equal | permitted, not realized | realized, not permitted |
|---|---|---|---|---|---|---|---|---|
| scan | bag meaning | 810 | 810 | 4 | 810 | 4 | - | - |
| where | bag meaning | 131 | 131 | 4 | 131 | 4 | - | - |
| limit | bag meaning | 61 | 61 | 4 | 61 | 4 | - | - |
| limit-offset | bag meaning | 61 | 61 | 4 | 61 | 4 | - | - |
| order | bag meaning | 20 | 20 | 4 | 20 | 4 | - | - |
| order-desc | bag meaning | 20 | 20 | 4 | 20 | 4 | - | - |
| order-limit1 | bag meaning | 6 | 6 | 4 | 6 | 4 | - | - |
| order-desc-limit1 | bag meaning | 8 | 8 | 4 | 8 | 4 | - | - |
| order-window | bag meaning | 14 | 14 | 4 | 14 | 4 | - | - |
| where-order-limit | bag meaning | 7 | 7 | 4 | 7 | 4 | - | - |
| distinct-nocase | bag meaning | 56 | 56 | 4 | 56 | 4 | - | - |
| group-concat | bag meaning | 744 | 744 | 4 | 744 | 4 | - | - |
| group-concat-sub-order | bag meaning | 16 | 16 | 4 | 16 | 4 | - | - |
| group-concat-sub-order | subquery order forgotten | 744 | 16 | 0 | 16 | 0 | A3: ["'5,7,6'"] | - |
| nested-limit-limit | bag meaning | 61 | 61 | 4 | 61 | 4 | - | - |
| nested-limit-where | bag meaning | 98 | 98 | 4 | 98 | 4 | - | - |
| nested-window-order | bag meaning | 14 | 14 | 4 | 14 | 4 | - | - |
| group-bare | bag meaning | 42 | 21 | 0 | 21 | 0 | A3: ['2,7', '1,5'] | - |
| group-bare | groups in g order | 21 | 21 | 4 | 21 | 4 | - | - |
| group-bare-count | bag meaning | 42 | 21 | 0 | 21 | 0 | A3: ['2,7,1', '1,5,2'] | - |
| group-bare-count | groups in g order | 21 | 21 | 4 | 21 | 4 | - | - |

Native outputs identical across the three versions (items 1, 2): True

### Item 3: slack sources

Tables: a(v) = 1,2,3; b(w) = 10,20,30; g(k) = 1,2,2,3; every combination of stored orders. `perm` = bag model (any k rows of the input, any arrangement).

| probe | SQL | index | perm | realized | same in all versions | realized with first column sorted | the one realized output | permitted, not realized |
|---|---|---|---|---|---|---|---|---|
| join-limit | `SELECT * FROM a, b LIMIT 2` | - | 72 | 18 | True | 18 | - | ['1,10', '2,10'] |
| group-limit | `SELECT k FROM g GROUP BY k LIMIT 1` | - | 3 | 1 | True | 1 | ('1',) | ['2'] |
| group-limit-desc-index | `SELECT k FROM g GROUP BY k LIMIT 1` | CREATE INDEX g_k_desc ON g(k DESC); | 3 | 1 | True | 1 | ('3',) | ['1'] |
| subquery-order | `SELECT * FROM (SELECT * FROM a ORDER BY v)` | - | 6 | 1 | True | 1 | ('1', '2', '3') | ['1', '3', '2'] |
| subquery-order-join | `SELECT * FROM (SELECT v FROM a ORDER BY v), b` | - | 362880 | 36 | True | 6 | - | ['1,10', '1,20', '1,30', '2,10', '2,20', '2,30', '3,10', '3,30', '3,20'] |

### Item 4: tables whose stored order is data

Rows id = 1..n, x = 10*id, s = rank of the row in the target. Queries `SELECT x FROM p` (full) and `SELECT x FROM p LIMIT 1` (first). Targets = all n! permutations.

| table | n | method | targets | full realized | first realized | full = reversed target |
|---|---|---|---|---|---|---|
| rowid | 3 | plain | 6 | 1 | 2 | 1 |
| rowid | 3 | reverse pragma | 6 | 1 | 2 | 1 |
| rowid | 3 | index | 6 | 1 | 2 | 1 |
| rowid | 3 | index+ANALYZE | 6 | 1 | 2 | 1 |
| rowid | 3 | index+pad column NULL | 6 | 6 | 6 | 0 |
| rowid | 3 | index+pad blob | 6 | 6 | 6 | 0 |
| rowid | 3 | index+pad blob+ANALYZE | 6 | 6 | 6 | 0 |
| rowid | 3 | index+pad blob+reverse | 6 | 0 | 0 | 6 |
| rowid | 3 | index+reverse | 6 | 1 | 2 | 1 |
| rowid | 4 | plain | 24 | 1 | 6 | 1 |
| rowid | 4 | reverse pragma | 24 | 1 | 6 | 1 |
| rowid | 4 | index | 24 | 1 | 6 | 1 |
| rowid | 4 | index+ANALYZE | 24 | 1 | 6 | 1 |
| rowid | 4 | index+pad column NULL | 24 | 24 | 24 | 0 |
| rowid | 4 | index+pad blob | 24 | 24 | 24 | 0 |
| rowid | 4 | index+pad blob+ANALYZE | 24 | 24 | 24 | 0 |
| rowid | 4 | index+pad blob+reverse | 24 | 0 | 0 | 24 |
| rowid | 4 | index+reverse | 24 | 1 | 6 | 1 |
| without rowid | 3 | plain | 6 | 1 | 2 | 1 |
| without rowid | 3 | reverse pragma | 6 | 1 | 2 | 1 |
| without rowid | 3 | index | 6 | 6 | 6 | 0 |
| without rowid | 3 | index+ANALYZE | 6 | 6 | 6 | 0 |
| without rowid | 3 | index+pad column NULL | 6 | 6 | 6 | 0 |
| without rowid | 3 | index+pad blob | 6 | 6 | 6 | 0 |
| without rowid | 3 | index+pad blob+ANALYZE | 6 | 6 | 6 | 0 |
| without rowid | 3 | index+pad blob+reverse | 6 | 0 | 0 | 6 |
| without rowid | 3 | index+reverse | 6 | 0 | 0 | 6 |
| without rowid | 4 | plain | 24 | 1 | 6 | 1 |
| without rowid | 4 | reverse pragma | 24 | 1 | 6 | 1 |
| without rowid | 4 | index | 24 | 24 | 24 | 0 |
| without rowid | 4 | index+ANALYZE | 24 | 24 | 24 | 0 |
| without rowid | 4 | index+pad column NULL | 24 | 24 | 24 | 0 |
| without rowid | 4 | index+pad blob | 24 | 24 | 24 | 0 |
| without rowid | 4 | index+pad blob+ANALYZE | 24 | 24 | 24 | 0 |
| without rowid | 4 | index+pad blob+reverse | 24 | 0 | 0 | 24 |
| without rowid | 4 | index+reverse | 24 | 0 | 0 | 24 |

EXPLAIN QUERY PLAN of `SELECT x FROM p` (3.46.0):

- rowid, index: success target [0, 1, 2]: QUERY PLAN / `--SCAN p; failure target [0, 2, 1]: QUERY PLAN / `--SCAN p
- rowid, index+pad column NULL: success target [0, 1, 2]: QUERY PLAN / `--SCAN p USING COVERING INDEX p_s_x; failure -
- rowid, index+pad blob: success target [0, 1, 2]: QUERY PLAN / `--SCAN p USING COVERING INDEX p_s_x; failure -
- without rowid, index: success target [0, 1, 2]: QUERY PLAN / `--SCAN p USING COVERING INDEX p_s_x; failure -
- without rowid, index+pad column NULL: success target [0, 1, 2]: QUERY PLAN / `--SCAN p USING COVERING INDEX p_s_x; failure -
- without rowid, index+pad blob: success target [0, 1, 2]: QUERY PLAN / `--SCAN p USING COVERING INDEX p_s_x; failure -

### Item 5: an index on the ORDER BY column

`evaluator` = list evaluator on stored order; `index order` = variant (index order, ties by rowid, reversed for DESC). perm/realized summed over the four tables; `tables equal` of 4.

| index | shape | evaluator | index order | perm | realized | tables equal |
|---|---|---|---|---|---|---|
| index on (k) | order | 870/870 | 870 | 20 | 20 | 4 |
| index on (k) | order-desc | 0/870 | 870 | 20 | 20 | 4 |
| index on (k) | order-limit1 | 870/870 | 870 | 6 | 6 | 4 |
| index on (k) | order-desc-limit1 | 6/870 | 870 | 8 | 8 | 4 |
| index on (k) | order-window | 870/870 | 870 | 14 | 14 | 4 |
| index on (k) | where-order-limit | 870/870 | 870 | 7 | 7 | 4 |
| index on (k, x) | order | 127/870 | 870 | 20 | 4 | 0 |
| index on (k, x) | order-desc | 127/870 | 870 | 20 | 4 | 0 |
| index on (k, x) | order-limit1 | 507/870 | 870 | 6 | 4 | 2 |
| index on (k, x) | order-desc-limit1 | 434/870 | 870 | 8 | 4 | 1 |
| index on (k, x) | order-window | 247/870 | 870 | 14 | 4 | 0 |
| index on (k, x) | where-order-limit | 447/870 | 870 | 7 | 4 | 1 |
| index on (k, x DESC) | order | 127/870 | 870 | 20 | 4 | 0 |
| index on (k, x DESC) | order-desc | 127/870 | 870 | 20 | 4 | 0 |
| index on (k, x DESC) | order-limit1 | 507/870 | 870 | 6 | 4 | 2 |
| index on (k, x DESC) | order-desc-limit1 | 434/870 | 870 | 8 | 4 | 1 |
| index on (k, x DESC) | order-window | 247/870 | 870 | 14 | 4 | 0 |
| index on (k, x DESC) | where-order-limit | 447/870 | 870 | 7 | 4 | 1 |

First mismatches with the evaluator (3.46.0):

- index on (k), order-desc: A3 stored (0, 1, 2): native ['7', '6', '5'], evaluator ['7', '5', '6']
- index on (k), order-desc-limit1: B4 stored (0, 1, 2, 3): native ['NULL'], evaluator ['1']
- index on (k, x), order: A3 stored (1, 0, 2): native ['5', '6', '7'], evaluator ['6', '5', '7']
- index on (k, x), order-desc: A3 stored (0, 1, 2): native ['7', '6', '5'], evaluator ['7', '5', '6']
- index on (k, x), order-limit1: A3 stored (1, 0, 2): native ['5'], evaluator ['6']
- index on (k, x), order-desc-limit1: B4 stored (0, 1, 2, 3): native ['2'], evaluator ['1']
- index on (k, x), order-window: A3 stored (1, 0, 2): native ['6', '7'], evaluator ['5', '7']
- index on (k, x), where-order-limit: A3 stored (1, 0, 2): native ['5'], evaluator ['6']
- index on (k, x DESC), order: A3 stored (0, 1, 2): native ['6', '5', '7'], evaluator ['5', '6', '7']
- index on (k, x DESC), order-desc: A3 stored (1, 0, 2): native ['7', '5', '6'], evaluator ['7', '6', '5']
- index on (k, x DESC), order-limit1: A3 stored (0, 1, 2): native ['6'], evaluator ['5']
- index on (k, x DESC), order-desc-limit1: B4 stored (0, 1, 2, 3): native ['NULL'], evaluator ['1']
- index on (k, x DESC), order-window: A3 stored (0, 1, 2): native ['5', '7'], evaluator ['6', '7']
- index on (k, x DESC), where-order-limit: A3 stored (0, 1, 2): native ['6'], evaluator ['5']

| index | shape | EXPLAIN QUERY PLAN |
|---|---|---|
| index on (k) | order | `--SCAN t USING INDEX t_k |
| index on (k) | order-desc | `--SCAN t USING INDEX t_k |
| index on (k) | order-limit1 | `--SCAN t USING INDEX t_k |
| index on (k) | order-desc-limit1 | `--SCAN t USING INDEX t_k |
| index on (k) | order-window | `--SCAN t USING INDEX t_k |
| index on (k) | where-order-limit | `--SCAN t USING INDEX t_k |
| index on (k, x) | order | `--SCAN t USING COVERING INDEX t_k_x |
| index on (k, x) | order-desc | `--SCAN t USING COVERING INDEX t_k_x |
| index on (k, x) | order-limit1 | `--SCAN t USING COVERING INDEX t_k_x |
| index on (k, x) | order-desc-limit1 | `--SCAN t USING COVERING INDEX t_k_x |
| index on (k, x) | order-window | `--SCAN t USING COVERING INDEX t_k_x |
| index on (k, x) | where-order-limit | `--SCAN t USING COVERING INDEX t_k_x |
| index on (k, x DESC) | order | `--SCAN t USING COVERING INDEX t_k_xd |
| index on (k, x DESC) | order-desc | `--SCAN t USING COVERING INDEX t_k_xd |
| index on (k, x DESC) | order-limit1 | `--SCAN t USING COVERING INDEX t_k_xd |
| index on (k, x DESC) | order-desc-limit1 | `--SCAN t USING COVERING INDEX t_k_xd |
| index on (k, x DESC) | order-window | `--SCAN t USING COVERING INDEX t_k_xd |
| index on (k, x DESC) | where-order-limit | `--SCAN t USING COVERING INDEX t_k_xd |

Runtime: 12.0 s
