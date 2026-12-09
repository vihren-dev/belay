# Realizable results: findings

Created 2026-11-29. Audience: the team. Status: experiment, not part of the model or its checks.

## Question

The possible results of a query (ADR 0034) can be too wide, and a conformance test does not
see it: a native run shows one result, and the test checks only that the model permits it
(issue #495). The idea under test is realizability: each result that the model permits is the
output of real SQLite on the same rows in some stored order, with the query text unchanged.
The idea has two parts.

- **A, a Lean theorem.** For each result that the meaning permits, there is a stored order of
  the table on which a deterministic list evaluator gives that result. The evaluator reads the
  rows in stored order, keeps the rows that pass WHERE, sorts them with a stable sort, and
  applies OFFSET and LIMIT.
- **B, a native test.** On a rearranged table, SQLite gives exactly the output of the list
  evaluator, with the order of the rows.

A and B together bound the meaning from above for the steps that they cover.

## Results

### A: the theorem holds for the fragment, at a small cost

The Lean experiment proved the following results over the bag module of the model. The proofs
used only the three standard axioms.

- **One block** (WHERE, ORDER BY, OFFSET, LIMIT): the lists that the meaning permits are
  exactly the outputs of the list evaluator on the permutations of the table
  (`observed_meaningBlock`). This is realizability and its converse, the sample direction.
- **An order-dependent aggregate** over a block, when the aggregate reads the tie groups of the
  block (`observed_aggregate`).
- **Nested blocks**: an inner block without ORDER BY and any outer block, with one stored order
  for both (`observed_meaningNested`).
- **A counterexample** (`forgetful_not_realizable`): when the inner block has an ORDER BY and
  the outer block reads its rows as a bag, the meaning permits `[2, 1]` for the rows 1 and 2,
  and no stored order gives it.

The cost is about 240 code lines. About 64 of them are general list laws that the bag module
lacks, for example "the stable sort of a sorted list is the list".

The composition law (`observed_bind_toBag`) needs one property of the inner step: its outputs
over all stored orders are closed under permutation. A block without ORDER BY has the
property. A block with ORDER BY can lose it: the counterexample with two rows shows this. (With
`LIMIT 1` each output has one row at most, and the property holds.) So a step that forgets an
order can make the meaning wider than the composed evaluator, and the theorem shows the exact
place.

### B: SQLite equals the list evaluator for the tested shapes, with one exception

[`native/RESULTS.md`](native/RESULTS.md) has the recorded run on SQLite 3.46.0, 3.51.0 and
3.53.4. The three releases gave the same results in each item.

- **Exact agreement for 18 shapes.** 18 query shapes, each on every stored order of tables of 3 to 6 rows
  (870 cases) and on 800 random cases of 10 rows: no mismatch. The shapes are scans, WHERE,
  LIMIT and OFFSET, ORDER BY with ties (ASC and DESC), DISTINCT with `COLLATE NOCASE`,
  `group_concat`, nested FROM subqueries, and a bare column with GROUP BY (SQLite takes the
  first row of the group in stored order).
- **Realized set = permitted set** for the 16 shapes of the fragment: the set of native outputs
  over all stored orders equals the set that the bag meaning permits, computed from its
  definition.
- **A flattened subquery breaks the agreement.** With the rows stored as 3, 2, 1 and no
  index, `SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x` gives `1, 2` in the three
  releases. The composed list evaluator gives `2, 3`. The plan shows that SQLite merges the
  subquery into the outer query and applies the LIMIT after the outer sort. An evaluator
  "limit after the outer sort" matches 870 of 870 cases, and the composed evaluator matches 66.
  SQLite realizes one output for each table, and the bag meaning permits more (4 of 31 in the
  four tables). An outer LIMIT, an outer WHERE, DISTINCT, an inner OFFSET, an inner
  `ORDER BY rowid` or a `MATERIALIZED` common table expression brings the composed evaluator
  back to 870 of 870. Each of the three shapes above that have a subquery with LIMIT had an outer LIMIT or an outer
  WHERE, so they did not show the problem.
  The bag meaning permits each native output of this item.
- **An index breaks the agreement.** With an index on the ORDER BY column, `ORDER BY k DESC`
  gives ties in reverse stored order. With an index on `(k, x)`, ties come in `x` order, and
  the realized set becomes smaller (4 of 20 outputs). An evaluator that follows the index
  order matches all cases. So the model's list evaluator is not a prediction of SQLite's
  order on a database with indexes. With these two exceptions, B is a claim about the 18
  tested shapes on the tested tables without indexes, not about all queries of the fragment.
- **Tables whose stored order is data.** For a table with INTEGER PRIMARY KEY, an added column
  `s`, an index on `(s, x)` and one more declared column make SQLite scan the index, and every
  order of the rows is reached (24 of 24 for 4 rows). Without the extra column, SQLite scans
  the table and only one order is reached. For a WITHOUT ROWID table, the index alone is
  sufficient. The method changes the schema, so it depends on the planner. The hidden rowid
  of a plain table does not.

### Slack: where SQLite gives fewer results than a bag meaning

| Query | Permitted by a bag meaning | Realized |
| --- | --- | --- |
| `SELECT * FROM a, b LIMIT 2` (3 x 3 rows) | 72 | 18 |
| `SELECT k FROM g GROUP BY k LIMIT 1` (3 keys) | 3 | 1 |
| `SELECT * FROM (SELECT * FROM a ORDER BY v)` | 6 | 1 |
| `SELECT * FROM (SELECT v FROM a ORDER BY v), b` | 362,880 | 36 |
| `group_concat` over an ordered subquery, order forgotten | 744 | 16 |
| `SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x` (four tables) | 31 | 4 |

Each row is a choice that the documentation leaves open and that the scan order of a table does
not control: the pairing order of a join, the order of the groups of GROUP BY, the ORDER BY
of a subquery, and the point at which the LIMIT of a merged subquery applies. A realizability test reports each of them as "permitted, not realized". The
report is correct, and the model permits these results on purpose.

## Conclusions

1. Realizability is provable for the steps whose only freedom is the scan order, and the proof
   is short when each step has the law "permitted lists = evaluator outputs over the stored
   orders". The laws compose through one condition, closure under permutation.
2. The native part is cheap (12 seconds for the whole run) and exact. It needs tables without
   indexes and without INTEGER PRIMARY KEY, or the index method for the other tables. It also
   found a query for which the composed list evaluator gives rows that SQLite gives for no
   stored order. So the sample of a nested query cannot always be the composition of the
   samples of its blocks: the evaluator must follow SQLite's query transformations there, or
   the model must say that the sample is a permitted result and not SQLite's result.
3. The approach does not bound the slack sources. They need a separate decision for each
   source: keep the wide meaning as documented behavior, or make the meaning narrower and
   follow SQLite.
4. The experiment used its own evaluator and meaning over the bag module, not the model's
   evaluator. To bound the model, the model needs the same laws for its own steps. The
   composable form of the bag meaning (comment on issue #309) gives them.

## How to run

- To replay the Lean proofs, use the parent of the commit with the title "refactor: retire
  the Lean realizability experiment" (pull request 532). A rebase changes the hash of that
  parent, so find it by the title. Each revision of the main line before the merge of pull
  request 532 also has the Lean files. At the parent revision, build the model package.
  From the repository root, run
  `experiments/realizable-results/lean/build.sh "$(mktemp -d)"`. The parent was the last
  revision before removal. The script compiled Lists, Block, Nested and Counterexample, then checked
  `Axioms.lean`. The nine theorem reports used only `propext`, `Classical.choice` and
  `Quot.sound`.
- Native: `cd experiments/realizable-results/native && python3 steer.py`.

The results here are from local runs. They are not evidence in the sense of ADR 0011.
