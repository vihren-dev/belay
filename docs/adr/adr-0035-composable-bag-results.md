# ADR 0035: Query meaning composed over bags

Date: 2026-11-29. Status: PROPOSED. Audience: designers and reviewers.
Changed 2026-11-30, after the owner's decisions of that day: the listing of all results is no
longer required (D1, D3); a certificate evaluator with two theorems (D1) and a membership check
in three levels (D7) replace it; the judge slice is removed (D10, D11); a code-structure rule is
added (D8); D2, D4 and D6 are corrected from the [membership-check
record](../records/membership-check-composability.md). After two reviews of the same day, these
parts are corrected: failures (D1, D6), the aggregate steps, `INTERSECT` and the certainty tests
(D3, D4), the certificate of expression subqueries and the write paths (D5), the visible choices
(D7), programs that read `Output.permitted` (D9), the slices (D11, D12) and the capability
effects (D13). Open owner decision 8 gets the program rule, and open decision 13 is new.
Evidence: the [realizability experiment](../../experiments/realizable-results/README.md), with
its [Lean notes](../../experiments/realizable-results/lean/NOTES.md) and its
[native run](../../experiments/realizable-results/native/RESULTS.md); the report in
[issue 496](https://github.com/vihren-dev/belay/issues/496); the
[membership-check record](../records/membership-check-composability.md) with its
[scripts](../../experiments/membership-check/README.md). All of these are local analysis, not
evidence in the sense of ADR 0011.
Related: [issue 309](https://github.com/vihren-dev/belay/issues/309) (results that depend on
the plan, with the design proposal of 2026-11-29),
[issue 494](https://github.com/vihren-dev/belay/issues/494) (`group_concat` over an ordered
subquery), [issue 495](https://github.com/vihren-dev/belay/issues/495) (one-sided evidence),
[ADR 0034](adr-0034-bag-results.md) (query results as bags),
[ADR 0030](adr-0030-conditional-creation-and-expression-grouping.md) D5 (the values of a group),
[ADR 0018](adr-0018-surface-sql.md) D1 and D6,
[ADR 0011](adr-0011-product-trust-and-development-integrity.md) (the judge lock), the
[simplification goal](../development/lean-simplification-goal.md).

## Overview

ADR 0034 made the output of a query a ranked bag or a choice between ranked bags. Inside a query,
the model still computes one list of rows, and the bags start at the last step of the outermost
query. Where a step inside the query reads an order that SQLite does not promise, the model has a
certainty check, or it has no check and gives one result as certain.

This ADR gives each query a meaning that is composed from one step for each clause, over the bag
module. Next to the meaning, the present list evaluator gets a *certificate*: the choices of the
steps that choose. With a certificate, evaluation stays deterministic. The *sample* is the
evaluation with the default certificate, and its rows are the rows of today. Two theorems connect
the evaluator and the meaning. A membership check, built on the certificate, tells whether one
given result is permitted. The work has two parts:

- **Part 1.** Add the missing operations to the bag module, and add a generic certificate module.
- **Part 2.** Integrate them in the model: the meaning of a query block, its composition across
  subqueries, the outputs and the membership check.

The owner's goal (2026-11-29): after the work, "we still have an evaluator which outputs a
specific answer and which we can use for conformance testing, but also we can correctly output
the set of permissible answers." The owner's clarification (2026-11-30): the purpose is to
*reason about* the set of permitted results, not to output it. A list of all permitted results
can have `n!` members, for example the arrangements of `group_concat` over `n` different values.

## Context

### The model at the revision of this ADR

All paths in this section are in `packages/belay-sqlite-model/Belay/Sqlite/Model/` (M).

**One list through all stages.** The evaluator reads each table in scan order (`Table.scanRows`:
rowid order, or primary-key order for a `WITHOUT ROWID` table), joins in written order
(`joinRows`, `M/Queries/Select/QueryJoins.lean`), filters (`filtered`), groups (`queryGroups`),
evaluates aggregates over the list of each group (`Aggregate.eval`), reads the group's row
(`Query.groupRow`), keeps the first of equal rows for DISTINCT (`distinctRecords`) and compound
operators (`CompoundOperator.combine`), sorts with a stable sort, and cuts the window
(`Query.results`, `M/Queries/Evaluation/QueryResults.lean`). Each stage gives one list.

**Bags at the end.** `Query.possibleResults` (`M/Queries/Evaluation/PossibleResults.lean`) is
`(windowResults offset limit (tieGroupRows …)).map canon`: the tie groups of the records of the
outermost query, and each choice of a window that cuts a group. `Output.ofResults` makes
`Output.rows` of one result and `Output.oneOf` of two or more.

**Certainty flags.** Each consumer that reads an order of an inner list has a Boolean check:

| Check | Where | Consumer |
| --- | --- | --- |
| `certainCut`, `Query.windowCertain` | `M/Queries/Evaluation/Subqueries.lean` | the window of a subquery |
| `SubqueryRun.firstCertain` | `M/Queries/Evaluation/ExprFault.lean` | a scalar subquery |
| `SubqueryRun.rowsCertain` | same | `IN` with a subquery |
| `SubqueryRun.sourceCertain` | same | a derived source (`QuerySource.join`) |
| `Query.distinctCertain` | `M/Queries/Evaluation/QueryResults.lean` | `SELECT DISTINCT` |
| `CompoundOperator.keepsCertain` | `M/Queries/Evaluation/CompoundRows.lean` | `UNION`, `INTERSECT`, `EXCEPT` |

A false check gives the fault `.may` (`ExprEval.lean`, `QueryRun.lean`), or, for a derived source,
no source rows (`M/Schema/Dispatch/QueryFunctions.lean`). The statement is then not ready
(`M/Schema/Dispatch/StatementStep.lean`), and its output is `Output.unmodeled`. Examples of
statements that are unmodeled only because of a check:

- `SELECT * FROM (SELECT * FROM t LIMIT 17) LIMIT 5` over 20 different rows (#309);
- `SELECT * FROM (SELECT * FROM t ORDER BY x LIMIT 1)` with a tie on `x` (#309);
- a scalar subquery `(SELECT v FROM t ORDER BY k LIMIT 1)` with a tie on `k` between rows with
  different values of `v`;
- `SELECT DISTINCT c` under `COLLATE NOCASE` over `'a'` and `'A'`, and the same for `UNION`.

The checks compare values that the sample order computed (`certainCut` compares the values of the
records; the `SubqueryRun` flags read the sample rows). So a check over an inner value that itself
reads an order, such as an aggregate under a window, does not see that choice.
`docs/semantic-subset.md` (lines 87 to 90) says more than this for ties in scalar and `IN`
subqueries. This is reasoned from the code, not tested.

**No check.** These values read an order that SQLite does not promise, and the model gives one
value as the certain result:

- `group_concat`, `string_agg`, `json_group_array` and `json_group_object` read the order of the
  group's rows. Issue 494: over `(SELECT * FROM t ORDER BY x)` with a tie on `x` and an index on
  `(x, id DESC)`, SQLite 3.51.0 gives `4,2,3,1`, and the model gives `2,4,3,1` as certain.
  `group_concat(x, sep)` reads pairs of a value and a separator, and drops the separator of the
  first row that it keeps (`concatRows` in `M/Queries/Evaluation/QueryEval.lean`).
- `sum`, `total` and `avg` read the order when one input is double-class (`Value.sumInput?` in
  `M/Queries/Evaluation/Summation.lean`: a REAL, a BLOB, or a TEXT that does not convert to an
  integer, for example `'0.5'` or `'abc'`). Two inputs are enough when one is an integer with an
  absolute value of at least 2^52. For `total` and `avg` over integer inputs, an order that
  overflows starts the approximate sum; whether this can change the value is not known (the
  record's search found no case, D4). Whether `sum` fails can depend on the order (D6).
- `min` and `max` over values that compare equal but differ give one of them. The member that
  SQLite gives depends on the plan: with an index, `max(x)` gives another tied member than
  without one (local probe `p3.sql` on SQLite 3.51.0).
- The row of a group (`Query.groupRow`, `Aggregate.decidingRow`, `Query.firstRowColumns`) is the
  first row in source order, or the row of the deciding `min` or `max` (ADR 0030, D5). This is
  the interim single-result rule of #309. The model has no bare columns:
  `resolveQueryBodyTraced` (`M/Queries/Select/QueryBodyTraced.lean`) refuses a result column or
  a `HAVING` condition that `groupedOutput` or `grouped` does not accept, with `.bareColumn`. So
  the row of a group changes a result only through the grouping terms, when the rows of a group
  have values that compare equal but differ, for example `'a'` and `'A'` under `NOCASE`.

**Prediction and judge.** The conformance runner predicts the output of a query with
`statementOutput` (`M/Programs/Scripts/StatementOutput.lean`): the one list of `Query.run`. The
judge (`judge/outputs.py`) compares it with the native rows as a bag, or by the recorded tie
groups. The possible results reach only the Lean runner (`NativeOutput.fits` in `compareOutputs`,
`packages/verifier-conformance/VerifierConformance/Tooling/Conformance/`), not the judge. A `null`
output gives `MODEL_UNSUPPORTED` (`predicted_verdict` in `judge/compare.py`) when the predicted
initial state agrees with the recorded one; otherwise the verdict is `DISAGREE`. Both checks
apply only to the native record versions with outputs (`WITH_OUTPUTS` in `judge/records.py`).
Each corpus in `judge/claims.json` lists `DISAGREE` as forbidden, so one `DISAGREE` fails the
verdict check.

**Proofs.** The surface reads results through `Resolved.Query.returnsResult_possible`
(`M/Tooling/Counterexamples/SelectExecutionRule.lean`): an output of `Output.ofResults` returns a
result with `P` exactly when each result in `possibleResults` has `P`.
`Run.send_returnsResult_select`
(`packages/belay/Belay/Sqlite/Tooling/Counterexamples/SelectExecution.lean`) lifts it to a
script run. The rules of `sql_select`
(`packages/belay/Belay/Sqlite/Queries/Automation/SqlSelectRules.lean`) are laws of the members
of `possibleResults`, for example `Query.mem_possibleResults_ungrouped`.

**The bag module.** `M/Bags/` has 27 files and 3,118 lines (1,818 code lines, scc 3.7.0). It has
`ND`, `Bag` with `map`, `filter`, `++`, `product` and membership, `Bag.arrange`, `Bag.take`,
`Bag.aggregate`, `Bag.distinct`, `Ranked`, `Ranked.rank`, `Ranked.window`, `Ranked.toBag`,
`Ranked.canon`, and the enumerations `rankLists`, `subBagsOf`, `windowResults`, `distinctResults`
and `permutationsOf`. `Bag.take_take` proves that two LIMITs permit the bags of one LIMIT; no
declaration outside `M/Bags/` uses it. The module has no `flatMap`, no choice per row and no
grouping. `tests/model_bag_imports_test.py` checks with `lean --deps` that its files import only
`Init` and each other.

### The experiment (#496)

The experiment is in `experiments/realizable-results/`. Its results are from local runs, so they
are not evidence in the sense of ADR 0011. It tests the idea that each result that a bag meaning
permits is the output of SQLite on some stored order of the rows.

**Part A, in Lean** (`lean/`, 242 code lines in `Realizable/`, over the bag module, with only the
axioms `propext`, `Classical.choice` and `Quot.sound`). For one block (WHERE, ORDER BY, OFFSET,
LIMIT), the lists that the meaning permits are exactly the outputs of a list evaluator over all
stored orders of the table (`observed_meaningBlock`). The same holds for an order-dependent
aggregate over a block (`observed_aggregate`) and for an inner block without ORDER BY under any
outer block (`observed_meaningNested`). The composition law `observed_bind_toBag` needs one
property: the outputs of the inner step over all stored orders are closed under permutation. An
inner block with ORDER BY can lose it; `forgetful_not_realizable` is the counterexample.

**Part B, native** (SQLite 3.46.0, 3.51.0 and 3.53.4). For 18 query shapes on tables without
indexes, SQLite gives exactly the output of the list evaluator on each stored order (870
exhaustive and 800 random cases for each shape). It fails in two situations:

- **An index.** Tied rows come in index order, for example in reverse stored order for
  `ORDER BY k DESC` with an index on `k`.
- **A flattened LIMIT.** For `SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x` with the rows
  stored as 3, 2, 1, SQLite gives `1, 2`. The plan shows that SQLite merges the subquery into the
  outer query and applies the LIMIT after the outer sort. The composed list evaluator gives
  `2, 3`, which SQLite gives for no stored order. The bag meaning permits both.

**Slack.** For these queries, a bag meaning permits more results than the tested builds gave:

| Query | Permitted | Realized |
| --- | ---: | ---: |
| `SELECT * FROM a, b LIMIT 2` (3 x 3 rows) | 72 | 18 |
| `SELECT k FROM g GROUP BY k LIMIT 1` (3 keys) | 3 | 1 |
| `SELECT * FROM (SELECT * FROM a ORDER BY v)` | 6 | 1 |
| `SELECT * FROM (SELECT v FROM a ORDER BY v), b` | 362,880 | 36 |
| `group_concat` over an ordered subquery, order forgotten | 744 | 16 |
| `SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x` (four tables) | 31 | 4 |

The sources are the pairing order of a join, the order of the groups of GROUP BY, the ORDER BY of
a subquery (kept for a single source, dropped in a join), and the point at which the LIMIT of a
merged subquery applies. The comment on #309 of 2026-11-29 cites the code of `select.c` 3.51.0
that moves the ORDER BY of a subquery to the outer query or deletes it. The SQLite documentation
promises none of these orders.

### The membership-check record

The [record](../records/membership-check-composability.md) asks how well the model can check
that one given result is permitted, without a list of all permitted results. Its rules are
tested by brute force on small random cases (`experiments/membership-check/`, local runs). Its
findings, used in D1, D6 and D7:

- A check with a certificate composes across every modeled clause and function. Its table
  "Tool 1" gives the certificate of each step that chooses (P1 to P8).
- A choice that the result shows (a *visible* choice) can be read from the result. A choice that
  a later step consumes (a *hidden* choice) needs a compact description of the permitted set
  (2b), a closed formula for the last hidden step (2c), or a search.
- Four shapes contain a known hard problem (2d): an integer `sum` over a chosen sub-bag
  (subset-sum), `group_concat` with a separator that a value contains or that is empty
  (3-PARTITION), a lossy projection after a join over a chosen sub-bag (exact cover), and a join
  of two chosen sources (balanced biclique). The reductions are reasoned, not tested. A fifth
  shape, a `sum`, `total` or `avg` with double-class inputs, has no reduction and no known
  efficient check.

## Decision

### D1. Three things for each query, and two theorems

- **The meaning.** A proposition over ranked results, `ND (Ranked (List Value))`: the results
  that SQLite may give. It is the composition of one step for each clause (D4, D5). Each step is
  a definition over the bags and ranked rows of the module, with a type of the form
  `… → ND (Ranked β)` or `… → ND (Bag β)`. The meaning is not computed. It has no error. On a
  query on which no valid certificate fails (D6, first case) it describes the results of the
  runs; on a query on which every valid certificate fails (D6, second case) it describes no
  output of SQLite, and the output is the error.
- **The evaluator with a certificate.** The present list evaluator, with one more argument: a
  certificate `c` that gives the choice of each step that chooses (the record's table "Tool 1").
  A certificate is finite data. For one query, database and context, the evaluator is a
  deterministic function from certificates to a run: a ranked result, a fault, an overflow and a
  mismatch, as `QueryRun` has them today (`M/Queries/Evaluation/QueryRun.lean`). A decidable
  predicate `Valid c` says that each choice in `c` is one that its step permits, for example
  that an arrangement of a group is a permutation of the group.
- **What a certificate holds.** Each choice that a step of the query makes over a list that
  SQLite does not order: an arrangement before a window (P1), the kept member of a class (P2,
  P3), an arrangement of the rows of an aggregate call (P4), the member of an extremum class
  (P5), the row of a group for each reader (P6), and the certificates of the subqueries with
  the row that a scalar subquery reads (P7, D5). The order inside a tie group of the outermost
  result (P8) is not part of a certificate: a ranked result keeps each tie group as a bag. A
  derived source, a CTE, a view and a compound term give a bag to the outer block (D2), so an
  outer step that reads an order over such a source reads its own arrangement (P1 or P4), not
  an order of the inner result.
- **The sample.** The evaluator with the default certificate `default`, which is valid. Its
  rows are the rows of `Query.results` today: scan order, stable sort, first rows. The present
  list functions get the certificate as an argument, and the sample is their call with
  `default`, so no second evaluator exists. The conformance runner predicts with the sample
  (D10). `Query.run` keeps these rows.

A run *fails* when one of these holds: its fault is not `.none`, its overflow is true, its
mismatch is true, or the fault of its source rows is not `.none`. `run c` is the ranked result of
the run with the certificate `c`. The theorems:

- **Sound**, for every modeled query: `∀ c, Valid c → ¬ fails c → meaning (run c)`.
- **Complete**, for every modeled query on which no valid certificate fails (D6, first case):
  `∀ r, meaning r → ∃ c, Valid c ∧ ¬ fails c ∧ (run c).canon = r.canon`.
- **Sample**, for the same queries: `∃ r, meaning r ∧ r.arrange (Query.results …)`. It is a
  corollary of soundness, of `Valid default`, and of the law that the sample list is an
  arrangement of `run default`.

On a query on which every valid certificate fails with the same error (D6, second case), the
output is that error, and completeness and the sample theorem do not apply: the meaning can
permit a result there, for example the NULL that `Aggregate.eval` gives for a `sum` that
overflows, but SQLite gives the error.

The sample is a result that the meaning permits, not a claim that SQLite gives it: for the
flattened LIMIT, SQLite never gives the sample `2, 3` (Context). A list of all permitted results
is not required. The present listing of the outermost window, `Query.possibleResults`, stays
only where it is exact (D9).

### D2. The meaning follows what SQLite documents

The meaning is the wide meaning: it permits each result that the SQLite documentation permits.

- **Order.** An ORDER BY gives order only to the rows of its own query block. That block's
  OFFSET and LIMIT, a scalar subquery that reads the first row, and the outermost result read
  it.
- **Sources read bags.** A derived source, a CTE, a view and a compound term pass their rows to
  the outer block as a bag (`Ranked.toBag`), also when they have an ORDER BY.
- **No order from plans.** The pairing order of a join and the order of the groups of GROUP BY
  are not orders of the result.
- **Values that read an order take each permitted order.** `group_concat`, `string_agg`, the
  JSON group aggregates, `sum`, `total` and `avg` with a double-class input, and `total` and
  `avg` over integer-class inputs on which one order overflows (D4) take each arrangement of the
  group, each call independently. For the last case it is not known whether the arrangement
  changes the value (D4); the step is exact in both cases. For `group_concat(x, sep)` the
  arranged items are pairs of a value and a separator. `min` and `max` give each value among
  the values that compare equal to the result. DISTINCT and `UNION` keep each permitted row of a set
  of equal rows (`Bag.distinct`). `INTERSECT` and `EXCEPT` keep a row of the left operand (D4).
- **The row of a group.** The subset has no bare columns (Context). Each reader of the row of a
  group (each result column, the `HAVING` condition, each `ORDER BY` term) reads the grouping
  terms on a row of the group that it chooses, independently of the other readers. The
  documentation says that such an expression "is evaluated with respect to an arbitrarily
  selected row" of the group. A deciding `min` or `max` call does not narrow this choice: the
  documentation ties only bare columns to the row of the call. This is an interpretation of the
  documentation; the subset has no case in which SQLite was seen to give a value that the
  interpretation does not permit. So the result `1.0` and `1` of
  `SELECT a+0, a+0, max(n) ... GROUP BY 1` (ADR 0030 D5) stays permitted. The choice changes a
  result only when a reader gives different values or JSON flags on the rows of a group, for
  example when the rows have grouping values that compare equal but differ. An aggregate call
  with `FILTER` is outside the modeled subset: the text frontend refuses it
  (`packages/belay-sqlite-text/Belay/Sqlite/Frontend/Grammar/Queries.lean`).

A value is *double-class* when `Value.sumInput?` (`M/Queries/Evaluation/Summation.lean`) makes it
a double: a REAL, a BLOB, or a TEXT that does not convert to an integer, for example `'0.5'` or
`'abc'`. An input of the other values is *integer-class*.

The wide meaning permits results that the tested SQLite builds never gave (the slack table). This
ADR accepts that: the documentation permits them, and a later SQLite build or another plan can
give them. Each step is one definition, so a later decision can narrow one step, with native
evidence, without a change to the other steps.

This decision ends the interim single-result rule of #309 and of ADR 0030 D5: the group's row
becomes a choice. It corrects #494: the order of the rows of `group_concat` over a derived source
is a choice, and the model no longer gives one value as certain.

### D3. Part 1: additions to the bag module

The module stays pure: its files import only the Lean core library and other files of
`M/Bags/`, it has no error type, and it has no SQL types. It gets:

- **Operations.**
  - `Bag.flatMap : (α → Bag β) → Bag α → Bag β`, for joins.
  - `Bag.traverse : (α → ND β) → Bag α → ND (Bag β)`: an independent choice for each row, for
    example a pick for each group.
  - `Bag.groupBy : (α → α → Bool) → Bag α → Bag (Bag α)`: the bag of the non-empty groups of a
    bag, under an equivalence that the caller gives. It is the bag form of `groups`
    (`M/Queries/Evaluation/QueryEval.lean`), which gives the same groups as a list in the order
    of their first rows. A group has no key: a reader of the grouping values reads them on a
    row of the group (P6). Its laws need that the relation is an equivalence; the comparison of
    the grouping terms under their collations is one.
  - `Bag.pick : Bag α → ND α` (one member) and emptiness, if a proof needs them as names (owner
    decision 5).
- **Relations on `ND`.**
  - `ND.Certain m := ∃ a, m = pure a`.
  - Inclusion `m₁ ≤ m₂ := ∀ a, m₁ a → m₂ a`, with a monotonic `bind`.
  - Sample lemmas: a result of `m` and a result of `f a` give a result of `m >>= f`, and each
    choice step permits the result of its list function on a list of the rows. Examples: LIMIT
    permits the first `n` rows, and DISTINCT permits the first row of each class.
- **List laws from the experiment.** A list law of the experiment
  (`experiments/realizable-results/lean/`), for example `stableSort_of_pairwise` or
  `exists_perm_take_eq`, moves to the module only when a named proof of slices 2 to 4 needs it,
  in the slice of that proof. The realizability laws (`observed_*`, `forgetful_not_realizable`)
  stay in the experiment.

The module gets no new enumeration and no relation `ND.Lists` between an `ND` value and a list.
The one listing that stays, the outermost window (D9), uses the present `windowResults` and
`mem_windowResults` (`M/Bags/WindowResultsLaws.lean`). The module does not get `Ranked.filter`
or a law for a window of a window: no step of D4 or D5 needs them.

### D4. Part 2: the meaning of one query block

The meaning of a query block is the composition of these steps. The table gives, for each
clause, the present list function, the step of the meaning, and the certificate of the choice
that the step adds.

| Clause | List evaluator today | Step of the meaning | Certificate |
| --- | --- | --- | --- |
| FROM, each source that is not a subquery | `Table.scanRows`, the rows of `before.t`, `json_each`, a pragma, the one empty row of a query without FROM | `Bag.ofList` of the rows | none |
| Joins | `joinRows`, `joinRow` | `Bag.product`, `Bag.flatMap` | none (pairing order is gone) |
| WHERE | `filtered` | `Bag.filter` | none |
| GROUP BY | `queryGroups` | `Bag.groupBy` | none (group order is gone) |
| Aggregates | `Aggregate.eval` | a function of the bag for an order-free call; `Bag.aggregate` for an order-reading call; the extremum class and a pick for `min` and `max` | an arrangement of the group for each order-reading call (P4); a member of the extremum class for each `min` and `max` call (P5) |
| Group row | `Query.groupRow`, `Aggregate.decidingRow`, `Query.firstRowColumns` | a pick from the rows of the group for each reader of D2 | a row of the group for each reader (P6) |
| HAVING | inside `records` | `Bag.filter` of the groups | none |
| DISTINCT | `distinctRecords` | `Bag.distinct` | the kept member of each class (P2) |
| Compound | `CompoundOperator.combine` | `UNION ALL`: `++`; `UNION`: `Bag.distinct` of `++`; `INTERSECT`, `EXCEPT`: `Bag.distinct` of the left operand, then `Bag.filter` by membership in the right operand | the kept member of each class: of both operands for `UNION`, of the left operand for `INTERSECT` and `EXCEPT` (P3) |
| ORDER BY | stable sort in `Query.results` | `Ranked.rank` | none |
| OFFSET, LIMIT | `drop`, `take` in `Query.results` | `Ranked.window` | an arrangement of the records of each tie group before the sort (P1) |
| Result columns | inside `records` | `Ranked.map` | none |

**Groups.** An aggregate query without GROUP BY has exactly one group, also over no rows, as
`queryGroups` has today: `SELECT count(*) FROM t` over an empty table gives one row, `0`. The row
of that empty group is the empty source row of the evaluator (`group.headD []`), not a pick. With
GROUP BY, no rows give no groups.

**Order-free and order-reading aggregates.**

- *Order-free.* `count(*)` and `count(x)`, and `sum`, `total` and `avg` over a group whose
  inputs are all integer-class and on which no order overflows (the test of D6). Their list
  function gives the same value on each permutation of the group, so `Bag.aggregate_of_perm`
  gives the step from the list function.
- *`min` and `max`.* `extremum` keeps the first of the values that compare equal to the
  extremum, so it is not invariant under permutation, and `Bag.aggregate_of_perm` does not apply
  to it. The step gives the extremum class of the bag (the non-NULL values that compare equal to
  the extremum, NULL when there are none), and the choice P5 picks one member of it.
- *Order-reading.* `group_concat`, `string_agg`, the JSON group aggregates, and `sum`, `total`
  and `avg` over a group with a double-class input or on which one order overflows. `SumState.add`
  folds the values in the order of the rows: a double-class input or an overflow starts the
  approximate sum, and the point at which it starts changes the result (ADR 0034 probe P7, the
  record's correction 2). The step is `Bag.aggregate`: each arrangement of the group, chosen by
  P4. For `sum`, an order that overflows fails, and D6 decides whether the query is modeled.
  `total` and `avg` never fail. For them, an order that overflows starts the approximate sum,
  but the record found no integer-class inputs on which this changes the value (`search7.py`:
  `MAX_INT, 1, -1` gives 2^63 in every order, and a search of lists of two to four integers
  found no case). So it is not known whether such a call reads the order. The step
  `Bag.aggregate` is exact in both cases: when every arrangement gives one value, it permits that
  value only. Only the certainty test (below) treats such a call as uncertain, which is
  conservative.

The steps that read SQL values (comparisons, collations, the sort keys of `compareSort`) take them
as arguments, as `Ranked.rank` takes its order today.

**`INTERSECT` and `EXCEPT`.** The meaning keeps a row of the left operand of each class, as
`CompoundOperator.combine` and `CompoundOperator.keepsCertain`
(`M/Queries/Evaluation/CompoundRows.lean`) do. `EXCEPT` removes each class that the right
operand has, so it can never give a row of the right operand. Whether SQLite can give the right
member of a class for `INTERSECT` is not verified (Not decided here). Until native evidence shows
it, the meaning, the certificate, the evaluator and the certainty test all use the left operand
only.

**Certainty tests.** Each step that chooses gets a decidable test with the law: when the input
of the step is certain and the test holds, every valid choice gives the same output. The tests
may be conservative. The present flags of `distinctCertain`, `keepsCertain` and the window become
these tests for their steps. New tests:

- an order-reading call that has at most one item, or whose items are all identical. An item
  is what the call writes for one row, not only its SQL value:
  - for `json_group_array`, the value and its JSON flag (`Expr.givesJson`): two text values
    `{}`, one with the flag and one without, give `[{},"{}"]` or `["{}",{}]`;
  - for `json_group_object`, the label, the value and the flag of the value; a row with a NULL
    label adds no member (`Json.groupMembers`) and is not an item;
  - for `group_concat` and `string_agg`, the pair of the value and the separator; a row with a
    NULL value adds nothing (`concatRows`) and is not an item;
  - for `sum`, `total` and `avg`, the value.

  An empty group has no item, so the call is certain. This is reasoned from the code; the record
  checks the decoders of D7 with NULL values, NULL labels and the flag (r18), not this test;
- a `min` or `max` call whose extremum class has identical values, or that has no value that is
  not NULL (the result is NULL);
- the row of a group: each reader of it (each result column, the `HAVING` condition, each
  `ORDER BY` term) gives the same value and the same JSON flag (`Expr.givesJson`) on every row
  of the group. A test of the values alone is not enough: `json_extract(j, '$.a')` can give the
  text `{}` as JSON on one row (an object) and as a string on another, and `json_array` of it
  then gives `[{}]` or `["{}"]`. This is reasoned from `Expr.givesJson` and
  `Json.extractGivesJson`, not tested.

A `sum`, `total` or `avg` call that is order-free (above) chooses nothing and needs no test. D9
uses the tests to select the output form, and D7 uses them in the membership check.

### D5. Composition across queries

- **Sources.** A derived source, a CTE, a view and a compound term are the bind of the inner
  meaning, followed by `Ranked.toBag`. The certificate of the outer query contains the
  certificate of the inner query.
- **Expression subqueries.** A scalar subquery, `IN` and `EXISTS`, also correlated ones, keep the
  present form. The expression evaluator stays a deterministic function of an evaluation context:
  `EvalContext.subqueries index outer` gives the run of subquery `index` for the values `outer`
  of an outer row (ADR 0018, D1). So expressions do not become `ND`-valued, and the laws of the
  expression evaluator stay.
- **The meaning of an expression subquery.** The meaning quantifies over the contexts whose
  answers its meaning permits:
  - An uncorrelated subquery has one answer for the whole statement, a result that its meaning
    permits. The context gives that answer for every outer row, as `EvalContext.RowFree` states
    for all subqueries of a context. SQLite evaluates such a subquery once and reuses the result
    ([lang_expr](https://sqlite.org/lang_expr.html#cosub), ADR 0034 probe P10).
  - A correlated subquery has an answer for each distinct value of `outer`: a result that its
    meaning permits over the outer cells that it reads. Outer rows with equal values share the
    answer (the record, rule 13c).
  - A scalar subquery reads one row of the answer: a row of the first tie group of the ranked
    result, any row when the subquery has no ORDER BY, and NULL when the result is empty. `IN`
    reads the rows as a bag, and `EXISTS` reads only whether a row exists.
  - A subquery is correlated when one of its column references, also in a nested subquery,
    reads a cell of an outer row. `Query.outer` is not this test: it is the number of cells of
    the queries around the subquery (`SubqueryShapes.outer` in
    `M/Queries/Select/SubqueryShapes.lean`), also when the subquery reads none of them. Slice 4
    decides correlation from the column references.
- **The certificate of expression subqueries (P7).** The context is not the certificate:
  `EvalContext.subqueries` is a function over all indexes and outer values, and it holds no
  inner certificates. The certificate is a finite table:
  - one entry for each uncorrelated subquery, and one entry for each correlated subquery and
    each distinct value of `outer` that the certificate gives a choice for;
  - each entry holds a certificate of the inner query, and for a scalar subquery an optional
    position of the chosen row in the first tie group of the inner result that this
    certificate gives.

  `Valid` of the table holds when the certificate of each entry is valid for its inner query
  over its outer values, and, for a scalar subquery, the position is absent exactly when that
  inner result is empty and inside its first tie group otherwise. A choice of the inner query
  can give an empty result where the default gives rows, so the position depends on the inner
  certificate. With no position the scalar subquery reads NULL. It is decidable by
  recursion over the nesting of the subqueries, which is finite. A missing entry stands for the
  default certificate, so the default table is empty and valid. The evaluator builds
  `EvalContext.subqueries index outer` from the table: the run of the inner query with the
  certificate of the entry for `index` and `outer` (the default when there is none), with the
  chosen row of a scalar subquery as its first row, so the present scalar reading
  (`rows.head?`) reads it. One run reads finitely many pairs of `index` and `outer`, so for
  completeness the table needs one entry for each pair that the run reads, from the
  completeness of the inner query.
- **Known limit.** One context gives one answer for each subquery and values of an outer row. So
  two calls of the same correlated subquery for the same outer row read the same rows, and so
  do two outer rows with the same values. Two uses of one CTE are different subqueries, because
  resolution copies a CTE for each use (`M/Queries/Select/CommonTableCopies.lean`), so they
  choose independently. This permits more than ADR 0034 probe P9 shows, where SQLite
  materializes the CTE once.

The flags `firstCertain`, `rowsCertain`, `sourceCertain`, `Query.windowCertain`, `certainCut`,
`Query.distinctCertain` and `CompoundOperator.keepsCertain` stop giving the fault `.may` on the
query path. Each becomes the certainty test of its step (D4), which selects the output form (D9).
`EvalContext.Quiet` (`M/Queries/Evaluation/ExprFault.lean`) and `EvalContext.QuietAt`
(`M/Queries/Evaluation/QueryPlainLaws.lean`) lose their two certainty conjuncts together.
"Certain" in a proof is the proposition `ND.Certain`. The statements that are unmodeled today
only because of a flag (Context) become modeled.

**Writes keep their refusals.** These write paths read the flags today:

- `INSERT … SELECT`: `Resolved.Query.productions` and `Query.productionOver`
  (`M/Schema/Rows/InsertSelectSource.lean`) read `Query.source` and `Query.run`: a source with a
  fault gives no production, and a run with the fault `.none` gives its rows to the write.
- The expressions of a write: `cellsReady` (`M/Schema/Writes/StatementClock.lean`, for the rows
  of `INSERT … VALUES` and of `UPSERT`), `updateJsonReady` and `deleteJsonReady`
  (`M/Schema/Writes/JsonReady.lean`) call `anyMayFail`, which reads the fault of
  `Expr.evaluate`. That fault is `.may` for a scalar subquery when `firstCertain` is false, and
  for `IN` when `rowsCertain` is false (`M/Queries/Evaluation/ExprEval.lean`).

`upsertJsonReady` (`M/Queries/Evaluation/JsonReady.lean`) reads no flag: it tests the conflict
clauses only for fallible calls. Each slice that stops a flag from giving `.may` on the
query path keeps the flag as a check on each of these write paths: a write is accepted only where
it is accepted today, and a statement that is refused today stays refused. The laws of the write
paths that use `EvalContext.Quiet` or `EvalContext.QuietAt` get the certainty of the subqueries
as a separate premise.

### D6. Failures

The meaning has no error (D1). The evaluator with a certificate can fail for one certificate and
not for another (a run *fails* as D1 defines it). A query is modeled in two cases:

- **No valid certificate fails.** The output comes from the results (D9), and the three theorems
  of D1 apply.
- **Every valid certificate fails with the same error.** Examples: the overflow of `sum` over
  `MAX_INT, 1`, a JSON call that certainly fails (`.must`; `Query.mustFail` requires a query
  without a source and not `LIMIT 0`), and a value bound to `LIMIT ?` that is not an integer
  (the mismatch). The output is that error, as today. Soundness holds with no
  case to check; completeness and the sample theorem do not apply (D1).

In every other case the readiness check refuses the query, and its output is `Output.unmodeled`:
some valid certificates fail and some do not, or they fail with different errors. Today
`Query.fails` reads only the groups of the sample order, so the model gives the outcome of that
order as certain. A `.may` fault of a real fallible call stays unmodeled, for example the
softened faults of a subquery (`Query.subqueryRun`) and a JSON call that may fail. The module has
no error type, and this ADR adds none to it.

**Where aggregates fail.** `Query.fails` evaluates the aggregates only when the query is an
aggregate query and its limit is not `LIMIT 0`. With `LIMIT 0` no group fails, so
`SELECT sum(x) FROM t LIMIT 0` over `MAX_INT, 1, -1` gives the empty result and is in the first
case. Otherwise `Query.fails` reads every group of `queryGroups` over the rows after `WHERE`,
also a group that `HAVING`, `OFFSET` or `LIMIT` removes later. The tests below apply to each of
these groups, and only when the query evaluates the aggregates.

**Exact test for `sum` over a fixed input bag.** Only `sum` fails (`Aggregate.fails`); `total`
and `avg` never fail. Over a bag of inputs that no choice selects (a NULL input is not an input
of the sum: `Value.sumInput?` skips it, and a group without other inputs gives NULL and does not
fail):

- if one input is double-class, no order fails: `SumState.add` sets the overflow only before
  the first double-class input, and a double-class input clears it;
- otherwise, if the total is outside the 64-bit range, every order fails, because the running
  sum leaves the range at some input and no input clears the overflow;
- otherwise, an order fails exactly when the sum of the positive inputs is above the maximum or
  the sum of the negative inputs is below the minimum: with the positive inputs first, the
  running sum passes the maximum, and every running sum lies between the two sums. An example is
  `MAX_INT, 1, -1` (ADR 0034 probe P16): one order overflows, and another gives
  `9223372036854775807`.

These items are reasoned from `SumState.add` and in the record (correction 3), not tested by a
script. With this test the readiness check is exact for a `sum` over a fixed input bag, and it
refuses exactly the queries of the third item. For `total` and `avg`, the same test tells
whether an order overflows; the certainty test of D4 then treats the call as uncertain, which is
conservative (D4).

**Conservative check.** Two cases have no exact test: a `sum` over a bag that an earlier choice
selects (for example under an inner LIMIT), and the fault of a fallible call that reads rows that
a choice selects (for example the row of a scalar subquery). There, the readiness check may refuse
more than it must. If such a refusal makes a statement unsupported that is predicted today and
whose failure does not depend on a choice, the slice stops for an owner decision.

### D7. Membership check

A membership check tells whether one given ranked result `r` is permitted: `∃ r', meaning r' ∧
r'.canon = r.canon`. It has three levels. Each level is defined for every modeled query on which
no valid certificate fails (D6).

- **Level 1: check with a certificate.** `checkWith c r := Valid c && !fails c &&
  (run c).canon == r.canon`. Its law follows from soundness: `checkWith c r = true` implies that
  `r` is permitted. By completeness, each permitted `r` has a `c` that passes. Required for each
  clause and function, in the slice that integrates it. The certificate of each step is in the
  table of D4 and in D5.
- **Level 2: automatic check.** `check r` gives `permitted`, `notPermitted` or `unknown`.
  - *Visible choices* are read from `r`. The choices of the outermost block are visible only
    for what `r` shows: its window and tie groups (P1, P8), and the kept member of each class
    of its DISTINCT or compound operator (P2, P3) that is in `r`. A class that the window of the
    block removes has a hidden choice.
  - The choice of an aggregate call (P4, P5) is visible only for a group whose row is in `r`,
    when a result column of the outermost block is the call itself, and no `HAVING` condition,
    `ORDER BY` term or DISTINCT of that block reads the call. A group that `HAVING` or the
    window removes, also for a reason that does not read the call (for example `ORDER BY` on a
    grouping key with `LIMIT 1`), or that DISTINCT merges with another, has a hidden choice. A
    visible choice is read as follows:
    - `min`, `max` (P5): the value in the result column.
    - `json_group_array`, `json_group_object` (P4), for a value that is not NULL: split the
      text at the commas outside strings and brackets, compare the items with the rendered
      inputs as bags, and compare the text with the text of the replayed order. A rendered
      input is the item of D4: NULL is written as `null`, a text with the JSON flag as JSON
      and without it as a string, and a row of `json_group_object` with a NULL label adds no
      member, so its position is free. Duplicate members of an object are kept. An empty group
      gives `[]` or `{}`. A NULL value (a BLOB input, with a fault) is not decoded. A parse and
      compare of the values is not enough: it accepts `[ 1 ]`, which the aggregate never
      gives. The record tests this with a stand-in renderer, with NULL values, NULL labels and
      the flag (r18); slice 2 proves the law of the decoder against the model's renderer. The
      `jsonb` forms are not analyzed and are hidden choices.
    - `group_concat`, `string_agg` (P4): only when the separator is constant, not NULL, and one
      character that no rendered value contains. A NULL value is permitted exactly when no
      value of the group is a text that is not NULL (`groupConcatValue`: an empty group or only
      NULL values). Otherwise split the text at the separator and compare the pieces with the
      values that are not NULL as bags; a NULL value adds nothing (`concatRows`). "Constant,
      not empty and in no value" is not enough: `a`, `b` with the separator `aa` gives `aaab`,
      whose first `aa` starts in a value (the record, table 2a, r18). A NULL separator is an
      empty separator, so it is not decodable.
    - `sum`, `total`, `avg`: not visible.
  - *Hidden choices* are all others, also the choices of the classes and groups that the
    outermost window, `HAVING` or DISTINCT removes. A hidden choice whose certainty test (D4)
    holds needs nothing. With `LIMIT 0` the result is empty and every valid certificate gives
    it, so `r` is permitted exactly when it is empty.
  - Any other hidden choice is found by a bounded search over certificates: at most `limit`
    evaluations of Level 1. The search runs over the valid choices of each step, so each step
    that chooses gives its candidates.
  - **Sound** (required): `check r = permitted` implies that `r` is permitted, and
    `check r = notPermitted` implies that it is not.
  - **Complete** (required when each choice is visible as above, or hidden with a certainty test
    that holds, and each choice of a removed class or group has a certainty test that holds):
    `check r ≠ unknown`. It is also complete when the search covers all valid
    certificates within `limit`. In other cases `unknown` is permitted, for example for the row
    of a group (P6) when a result column maps two grouping values to one value.
- **Level 3: compact description and closed formulas.** The compact description of the record
  (2b), the closed formulas for the last hidden step (2c), and certainty recovery: a test that
  the output of a step is certain over an uncertain input, for example `count(*)` over an inner
  `LIMIT 2` of at least two rows. One optional slice after the others, with its own line budget;
  the owner decides on it after slice 4 (owner decision 10). The idea that a tactic searches and
  the kernel checks only the certificate is not tested.

**Hard shapes.** Four shapes of the record (2d) contain a known hard problem: an integer `sum`
over a chosen sub-bag (subset-sum), `group_concat` with a separator that a value contains or
that is empty or NULL (3-PARTITION), a lossy projection after a join over a chosen sub-bag
(exact cover), and a join of two chosen sources (balanced biclique). The reductions are
reasoned, not tested. A fifth shape, a `sum`, `total` or `avg` with double-class inputs, has no
reduction and no known efficient check. These shapes are a known weakness. Level 2 searches up to
its limit and then gives `unknown`; the client then gives a certificate to Level 1. The limit is an
argument of `check` with a default value (owner decision 9).

**Flexibility.** Level 1 is the primitive. Each automatic check is a helper over it: it finds a
certificate and calls Level 1, or it proves that no certificate exists. No result that a
certificate can show is closed to a client.

**Manual proof.** A proof remains necessary for a claim over a symbolic database: "for every
database with this schema, the result is permitted". The laws of the steps are the tool, and the
proof gives one witness for each step that chooses, as a certificate does. A proof also remains
necessary for "not permitted" in a hard shape above the search limit.

### D8. Code structure

- **Generic module.** A new directory `M/Certificates/`, a sibling of `M/Bags/`, has the generic
  certificate and membership machinery. Its files import only `Init`, `M/Bags/` and each other.
  It has no SQL types. It contains:
  - the interface of a step that chooses: its choice type, default choice, validity, meaning
    step, step with a choice, and the two laws (sound and complete);
  - the optional parts of the interface: a certainty test with its law, the candidates for the
    search, a decoder that reads a visible choice from a result with its soundness law, and a
    closed formula (Level 3);
  - combinators: a chain of two steps, and one independent choice for each member of a bag
    (over `Bag.traverse`), each with its sound and complete laws;
  - the Level 1 check and the bounded search, with their laws.
- **One place for each step.** Each clause or function that chooses provides its instance of the
  interface in its own file or in a sibling file named after it: the choice type, the default,
  the meaning step, the step with a choice, the two laws, and optionally the decoder, the
  certainty test and the closed formula.
- **Dispatch.** `Aggregate.eval` (`M/Queries/Evaluation/QueryEval.lean`) is one `match` over all
  aggregates, and `Aggregate.fails` and `Aggregate.decidingRow` are two more. The conflict with
  "one place" is small: most arms call one value function (`extremum`, `groupConcatValue`,
  `sumOf` in `Summation.lean`, `Json.groupArray` and `Json.groupObject` in
  `M/Values/Json/Group.lean`), and `countRows` and `count` choose nothing. The end property is:
  each arm of a dispatch `match` calls one definition of the step's files, and has no logic of
  the choice. The arrangement of a call is an argument of `Aggregate.eval`, one for each call,
  because one list feeds all calls of a group today. The review of slice 2 checks the end
  property; this ADR adds no permanent reviewer rule.
- **Checks.** An import test like `tests/model_bag_imports_test.py` checks the imports of
  `M/Certificates/`. Each file stays below the 200-line limit of the workspace rules; a step
  whose certificate material does not fit in its file moves it to a sibling file.

### D9. Outputs for users

The design of the output form and of programs that read it is owner decision 8. The
recommendation:

- **The listed forms stay where a listing exists today.** `Output.rows` and `Output.oneOf` come
  from `Output.ofResults` of `Query.possibleResults`, without a change of their definitions, when
  the query is *listable*: the certainty test of every step that chooses holds, except the
  outermost window and tie groups. Then the inputs of the window are certain, and the
  listing law holds: `listable → (r ∈ possibleResults ↔ ∃ r', meaning r' ∧ r'.canon = r)`. It
  follows from the theorems of D1, the certainty laws of D4 and `mem_windowResults`.
- **A new form for the other queries.** `Output.permitted (result : Ranked (List Value))`: one
  permitted result, the canonical form of the run with the default certificate; the meaning
  gives the others.
- **Claims on outputs** (`M/Programs/Claims/QueryOutputs.lean` and `OutputPermits.lean`).
  - `Output.returnsResult`, `Output.hasRows` and `Output.hasNoRows` are universal over the
    results of an output, so they are false on `Output.permitted`, as they are on
    `Output.unmodeled`. A universal claim about such a query is a claim over the meaning, proved
    with the laws of the steps.
  - `Output.Permits (.permitted r) list` is `r.arrange list`: the sample is a result that SQLite
    may give, so this existential reading is sound.
  - `Output.Equivalent` relates `Output.permitted` to no output, also not to itself: two queries
    with different meanings can have the same sample. So `Output.Equivalent` is no longer
    reflexive. `Output.equivalent_equivalence` becomes its symmetry and transitivity, and
    reflexivity on each output that is not `Output.permitted`.
- **Programs** (`packages/belay/Belay/Sqlite/Programs/`). The program layer is universal:
  `Sql.Branch` (`Claims/ExecutionBranches.lean`) continues with each observation that
  `OutputChoice` permits, `Sql.check` and `check_query` require the postcondition on each
  branch, and `Sql.SucceedsFrom`, `Sql.ExecutionSucceeds` and `OutputChoice.Checked` require the
  continuation on the actual output and on each listed result of `Output.oneOf`. If a program
  continued with `Output.permitted` as one more observation, these rules would check the
  continuation only on the sample, and a claim that is false for another permitted result would
  become provable. So the program layer must not continue through `Output.permitted` by the
  output alone. Two rules are sound (owner decision 8):
  - **Stop.** A step with an execution whose output is `Output.permitted` acts as a stopped
    step: `Sql.runFrom` and `Sql.Branch` record that output, keep the connection and return no
    value, as for `.ended`. So `Sql.check`, `check_query` and `Sql.SucceedsFrom` are false at
    it, and `Sql.ExecutionSucceeds` and `OutputChoice.Checked` are false on it. The decision
    procedures stay. Cost: a claim about a later statement of such a program, also a claim that
    does not depend on the result, is no longer provable. Two programs that stop at
    `Output.permitted` outputs with the same sample have equal stopped branches, so
    `Sql.EquivAt` compares them as it compares two programs that stop with the same unmodeled
    reason today.
  - **Continue over the meaning.** `Sql.Branch` continues from a `.permitted` execution with
    the output itself and with `.rows r'` for each `r'` that the meaning of the statement
    permits; `OutputChoice` gets the meaning of the statement as an argument for this case.
    `Sql.ExecutionSucceeds` and `OutputChoice.Checked` require the continuation on
    `.permitted r` and on each such `.rows r'`. `Sql.runFrom` continues with the output, which
    the branches contain, so `Sql.Branch.actual` holds. Cost: the program layer reads the
    meaning of a statement from the model; `Sql.decidableSucceedsFrom` and the decision of
    `Sql.check` hold only for programs without a `.permitted` output, so they move to a Boolean
    check with a law, and a claim that passes such a step is proved by hand over the meaning.
  - The recommendation is the second rule (owner decision 8, D13).
  - In both rules `runScriptStep` does not change. The conformance runner reads it directly
    (`RunPass.lean` in `packages/verifier-conformance/VerifierConformance/Tooling/Conformance/`),
    so its runs do not change.
- **Other consequences in the code.**
  - `Query.possibleResults` keeps its definition. Outputs read it only for a listable query.
    The runner reads it for every query through `possibleOn` and `NativeOutput.fits`, as
    today; neither changes.
  - `Output.beq` grows from 25 to 36 cases, so `DecidableEq Output` keeps working. Each other
    `match` over `Output`, for example `Output.endsRun`, gets one case. `queryResult` gives the
    sample rows for `Output.permitted`. `StatementExecution.expand`
    (`M/Programs/Scripts/StatementExecution.lean`) gives one execution for it.
- **Bridge laws.** `Resolved.Query.returnsResult_possible` and `Run.send_returnsResult_select`
  get the premise that the query is listable. The rules of `sql_select` are restated as laws of
  the steps of D4.

A statement changes from `Output.rows` or `Output.oneOf` to `Output.permitted` when a step that
chooses, other than the outermost window and tie groups, has a certainty test that fails:

- `group_concat`, `string_agg` and the JSON group aggregates over a group with two or more
  different items (#494 is one case);
- `sum`, `total` and `avg` with a double-class input over two or more inputs that are not all
  identical, and `total` and `avg` over integer inputs on which one order overflows (the test
  is conservative there: no such inputs are known whose value depends on the order);
- `min` and `max` over an extremum class with different values;
- a reader of the row of a group that differs between the rows of the group.

The tests are conservative, so some statements whose result does not depend on the order also
change. The sample of each such statement does not change. The statements that are unmodeled
today only because of a flag become modeled, with one of the three forms.

### D10. Conformance

- **No judge change.** The prediction format, the judge, `integrity/judge.lock.json` and the Lean
  runner check do not change. The runner predicts with the sample, also for a query with the
  output `Output.permitted`.
- **Consequence.** A permitted native result that differs from the sample more than the judge
  accepts (as a bag, or by the recorded tie groups) gives `DISAGREE`. Each corpus forbids
  `DISAGREE` (`judge/claims.json`). This stays so until Level 2 or 3 feeds conformance. That is
  future work, and it needs its own judge pull request with the owner's approval.
- **Stability.** The rows of the sample do not change in any slice. So the predictions of today do
  not change, except that a statement whose failure depends on a choice becomes unsupported
  (D6), as a correction. New predictions appear only for newly modeled statements. If a slice
  makes a statement of a corpus newly modeled and its verdict becomes `DISAGREE`, the slice stops
  for an owner decision (owner decision 11).
- **One-sided evidence.** Issue 495 stays open. Conformance checks the sample, not the set of
  permitted results: a model that permits too many results passes. Part A of the experiment is
  not a check of the model (Not decided here).

### D11. Slices

One task file and one status file cover the slices. Each commit that changes what a user sees
updates `docs/semantic-subset.md` and the user documentation in the same commit.

| Slice | Content |
| --- | --- |
| 1 | The additions to the bag module (D3) and the generic module `M/Certificates/` with its import test (D8). No other change. |
| 2 | One block over every source that is not a subquery (D4): tables, the tables of the initial database (`Source.initialTable`), `json_each` (`Source.each`), pragma sources (`Source.pragma`) and a query without FROM. In it: the meaning, the certificate arguments, the sound and complete theorems, the listing law, `Output.permitted` and the program rule of owner decision 8 (D9), the certainty tests, Level 1 and Level 2 for the block (D7), the order-reading values (#494 within one block, the group row of #309), the readiness check of D6, the restated bridge laws and `sql_select` rules (D9), and the correction of `docs/semantic-subset.md` for the certainty flags. `Query.distinctCertain` stops giving `.may`. The existing mutants of `conformance/possible_result_mutants.py` stay: `Query.possibleResults`, `windowResults`, `possibleOn` and `NativeOutput.fits` do not change. |
| 3 | Derived sources, CTEs, views and compound terms (D5): the nested LIMIT becomes modeled; `sourceCertain` and `keepsCertain` stop giving `.may`. |
| 4 | Expression subqueries (D5): the certificate table of P7 and the contexts that the evaluator builds from it; `firstCertain`, `rowsCertain`, `windowCertain` and `certainCut` stop giving `.may` on the query path and stay as checks on the write paths of D5; `EvalContext.Quiet` and `EvalContext.QuietAt` change together. If the owner accepts decision 7, slice 4 also deletes `experiments/realizable-results/lean/` and writes into the findings the last revision that builds it. |
| 5 | Optional, if the owner decides it after slice 4: Level 3 (D7), with its own line budget. |

### D12. What each slice shows

- **Slice 1.** The modules build with no `sorry`, and the import tests of both modules pass.
  Small examples, decided by `decide +kernel`, show each new operation and each combinator, and
  show Level 1 and the bounded search on a step of the examples. The predictions and the
  verdicts do not change.
- **Slice 2.** The sound and complete theorems, the sample corollary and the listing law hold for
  every query block over sources that are not subqueries. Level 2 is sound, and complete in its
  required cases. Kernel examples show the outputs of `group_concat` over a tie, of a grouping
  term over a group with `'a'` and `'A'` under `NOCASE`, of a grouping term that gives JSON on
  one row and text on another, of DISTINCT under `NOCASE`, of `min` over a tie, of `sum` over
  `MAX_INT, 1, -1` (refused), over `MAX_INT, 1` (the error) and over `MAX_INT, 1, -1` with
  `LIMIT 0` (the empty result), and of `total` over `MAX_INT, 1, -1`, whose meaning permits only
  2^63 although one order overflows. They also show Level 2 with a visible choice, with an
  aggregate that `HAVING` reads (a hidden choice), with a group that `ORDER BY` on a grouping
  key and `LIMIT 1` removes (a hidden choice), with a search that finds a certificate, and with
  a search that stops at its limit (`unknown`), and the program rule of owner decision 8 on a
  program that continues after a statement with the output `Output.permitted`. Authored conformance
  cases, recorded from native SQLite, cover each newly modeled shape. The existing mutants of
  `conformance/possible_result_mutants.py` are still killed. The verdict of each corpus is the
  same as at the start of the slice, except for the statements of D6, which the slice lists.
  The slice lists each test and claim that changes under D9 with its restatement (owner
  decision 13).
- **Slice 3.** The theorems hold for nested blocks. Authored cases cover the nested LIMIT of #309
  and `UNION` under a collation. A kernel example shows that Level 1, with a certificate, accepts
  SQLite's `1, 2` for the flattened LIMIT, and another shows an ORDER BY in a derived source with
  an outer `group_concat` (#494).
- **Slice 4.** The theorems hold with expression subqueries. Authored cases cover a scalar
  subquery and an `IN` subquery over a tie, correlated and uncorrelated. Kernel examples show
  that an uncorrelated subquery in a query over another table, with outer cells in scope, has
  one answer for all outer rows, and that a scalar subquery with a tie in its first tie group
  gives each row of that group with a certificate. Each write path of D5 refuses the statements
  that it refuses at the start of the slice.
- **Slice 5.** Its evidence is decided with it.

An authored case whose native rows differ from the sample gives `DISAGREE` (D10), so the authored
cases use data on which the tested builds give the sample, and a kernel example covers the other
results. Each authored case has a test timeout, as the repository requires. Each slice ends with
`just test-full`, `just verdict` and the mutant tests that it changes.

### D13. Line budget and capability effects

The last recorded count of the simplification goal is 102,024 code lines (ADR 0034 milestone,
change `pmvpzukutqxx`, a local count with scc 3.7.0). The goal is at most 45,000. The guesses
below are net changes of the goal's full scope from the revision before the experiment of #496
(change `qwynurnwwqnq`, the parent of the experiment commit `mukonmwuumqn`). Its Lean code is
the code of that count. The experiment's Lean part (253 code lines) comes with this ADR (owner
decision 7) and is not in the guesses; slice 4 deletes it, so from the revision with the
experiment, the net change after slice 4 is 253 lines lower than the total below.

These numbers are guesses, not measurements. The enumerations of a full listing and their laws
are gone; the certificate arguments, the two theorems for each step, the certainty tests,
Level 2 and the program rule of D9 are new.

| Slice | Guess (code lines, net) |
| --- | --- |
| 1 | +550 to +850 (bag module +300 to +450, `M/Certificates/` +250 to +400) |
| 2 | +700 to +1,300 |
| 3 | +250 to +450 |
| 4 | +250 to +450 |
| Total of slices 1 to 4 | +1,750 to +3,050 |
| 5 (optional) | not estimated; decided with the slice |

The experiment needed 242 code lines for the block, the aggregate and the nested theorems over
its own small evaluator. The model has more clauses and the bridge laws of the surface. ADR 0034
measured 1,952 lines against an estimate of 770 to 1,020, so these guesses can also be low. The
second program rule of owner decision 8 adds more than the first; the guesses do not include
that difference. Each slice records measured counts with the counter of the goal, as ADR 0034
D10 did. If a slice ends above its part, the work stops for an owner decision (owner decision
6).

**Capability groups of the simplification goal.** The goal's scoring rule says: "A group
receives one point only when its complete baseline capability remains. A partial loss, narrower
supported domain, stronger proof assumption, weaker conclusion or missing execution quantifier
receives zero. Renaming and generic proof derivation receive full credit when the original
claims remain derivable." New features do not offset losses. Each loss needs an explicit owner
decision and the corresponding specification amendment before implementation. Success needs 27
of the 30 groups, with every essential group (S01 to S04, S06).

Under this rule as written, these groups score zero:

- **M07** (aggregation, grouping, DISTINCT, compounds, ordering, LIMIT and OFFSET alternatives):
  a narrower supported domain, because a `sum` whose overflow depends on the order becomes
  unsupported (D6), and weaker conclusions, because an order-reading aggregate, `min` or `max`
  over a tie, a grouping term over a group with different values, and DISTINCT or `UNION` under
  a collation give `Output.permitted` where the output was one result. The group also becomes
  wider (the nested LIMIT and more statements become modeled), which does not offset the loss.
- **M08** (expression and correlated subqueries, derived sources, CTEs, views): weaker
  conclusions for order-reading values over a derived source (#494). The conservative check of
  D6 can also refuse a `sum` under an inner LIMIT (a narrower domain); the slice then stops for
  an owner decision.
- **M10** (JSON aggregates): a weaker conclusion, because `json_group_array` and
  `json_group_object` give each arrangement of the group.
- **S04** (claims over every database, essential): a stronger proof assumption, because the
  bridge laws get the premise that the query is listable (D9), and weaker conclusions, because
  a claim that an order-reading value, a `min` or `max` member or a grouping term over a group
  with different values is one value stops being provable.
- **S03** (programs) and **S06** (complete-execution equivalence), both essential: with the stop
  rule (p1) of owner decision 8, a narrower domain. With the rule that continues over the
  meaning (p2), the decision procedures of programs get the premise that no step has the output
  `Output.permitted`: a stronger proof assumption.

So the rule as written gives 24 of 30 groups and loses three essential groups: the goal fails.
A restatement over the meaning does not make the original claims "remain derivable": each
original claim says that one value is certain where SQLite permits more, so it is false for
SQLite and cannot be derived from a correct model.

This ADR therefore does not claim that these groups are retained under the present rule. It
proposes an amendment of the rule (owner decision 13), because the goal also makes SQLite
semantics for retained behavior mandatory regardless of score. ADR 0034 decision 4 is a related
precedent: there the owner counted S04 and S06 as retained when claims that a result without ORDER
BY is one sorted list were restated on bags. That decision applies to ADR 0034 only. Slice 1 changes
no capability; slice 2 does not start before decision 13 and, if it is taken, the amendment of the
goal. Slice 2 lists each affected test and claim with its restatement.

## Consequences

- **The model says what SQLite permits inside a query.** A step that reads an order SQLite does
  not promise gives each permitted result, not one result as certain. #494 and the group row of
  #309 are corrected.
- **More statements are modeled.** The statements that the certainty flags refuse today get
  outputs. The flags stay as certainty tests, and as checks on the write paths (D5).
- **One answer stays.** The rows of the sample evaluator do not change, so the runner keeps one
  prediction for each output. The predictions of today do not change, except that a statement
  whose failure depends on a choice becomes unsupported (D6).
- **Two-sided theorems without a list.** Soundness and completeness bound the results of the
  evaluator from both sides against the meaning, for every modeled query on which no valid
  certificate fails. The conformance evidence stays one-sided (#495).
- **Membership is checkable.** Each permitted result has a certificate that Level 1 checks.
  Level 2 decides the common cases; hard shapes need a certificate from the client.
- **Claims become weaker where SQLite is free.** A claim that reads a value of `group_concat` or a
  grouping term over a group with different values stops being provable as a single value. It is
  restated over the meaning. A program that continues after such a query needs the rule of
  owner decision 8 (D9).
- **Newly modeled statements can disagree.** Where SQLite gives a permitted result other than the
  sample, the verdict is `DISAGREE` until a later judge change (D10).

## Alternatives considered

**Keep the bags at the end and add more checks.** Each order-reading value would get a certainty
check, as `distinctCertain` today. This does not correct #494 for queries that are modeled
today: the check would make them unmodeled. Each new shape needs a new check, and no theorem
says that the checks are complete.

**A computed listing of all permitted results.** The first version of this ADR (2026-11-29)
required it, with a listing theorem and an `ND.Lists` law for each enumeration. A listing can
have `n!` members, the runner needed a limit, and the judge needed a second rule. The owner's
purpose is to reason about the set (Overview), which the certificate evaluator and the membership
check serve without a list.

**One evaluator over a choice monad.** The evaluator could be written once over a monad with a
reorder at each point where SQLite is free, and run with the identity monad for the sample and
`ND` for the meaning. But each reorder is a permutation, so the meaning would go over
arrangements: `n!` lists where one bag suffices. The laws that users prove with are the laws of
bags, not of permutations.

**A meaning or a sample that follows SQLite's plans.** The meaning could permit only the
results that SQLite realizes, or the sample could apply the flattener. Both need a model of the
planner: indexes, the flattener, the deletion of an ORDER BY in a subquery. #496 shows two places
where the list evaluator and SQLite differ (an index, a flattened LIMIT), and each SQLite release
can change them. A new sample also changes predictions of statements that are modeled today.

**`ND`-valued expressions.** The expression evaluator could give `ND Value`. Each expression law
would then be a law of `ND`, and every proof that reads an expression would change. D5 keeps the
expressions deterministic over a context.

## Not decided here

- **Writes that read the order of a query.** A meaning for `INSERT … SELECT` and the writes with
  an order (`Resolved.Query.productions`, `Table.accessOrders`, `Query.totallyOrdered`). They keep
  their rules and their refusals (D5).
- **Issue 495.** The one-sided evidence, whether realizability (Part A) becomes a check of the
  model, and whether Level 2 or 3 feeds conformance (D10).
- **The claim-proof tactic** of the pilot record of #488, and a tactic that searches for a
  certificate (D7, Level 3).
- **ORDER BY and FILTER inside aggregates, window functions and bare columns.** The restrictions
  stay.
- **Narrowing a slack source.** Each one needs native evidence and its own decision (D2).
- **Shared choices.** Whether two uses of one CTE share one choice (D5, known limit).
- **The right member of `INTERSECT`.** The model and the meaning keep the left member of a class
  (D4). Whether SQLite can give the right member is not verified. If native evidence shows it,
  the meaning, the certificate, the evaluator and the certainty test of `INTERSECT` change
  together to members of both operands. `EXCEPT` can never give a right row.

## Owner decisions

**Decided by the owner on 2026-11-30.**

- A listing of all permitted results is not required (D1, D3).
- The certificate evaluator with its sound and complete theorems (D1), and the membership check
  in three levels (D7).
- The judge slice is removed: no change of the prediction format, the judge or the lock (D10).
- The code-structure rule (D8).

**Open.** The numbers continue the list of 2026-11-29.

1. **The meaning.** The wide meaning that follows the documentation (D2, recommended), or a
   realizable meaning that follows SQLite's plans.
2. **The sample.** The present evaluator, a result that the meaning permits (D1, recommended), or
   a sample that follows SQLite's transformations, such as the flattener.
3. **The judge.** Superseded by the decision of 2026-11-30 to remove the judge slice.
4. **Large outputs.** Superseded: the exact `Output` of a full listing and the runner limit are
   gone with the listing. Decision 8 replaces it.
5. **`pick` and emptiness.** As primitives of the module, or derived (recommended): the module
   already has membership of a bag and `Bag.card`, so `Bag.pick b` is `fun a => a ∈ b` and
   emptiness is `b.card = 0`, each in one line, with the present laws. Slice 2 adds a primitive
   only if a proof shows the need.
6. **Line budget.** Accept the guesses of D13, +1,750 to +3,050 code lines for slices 1 to 4,
   with a stop for an owner decision when a slice ends above its part (recommended), or fix a
   lower budget and narrow the slices.
7. **The experiment.** `experiments/realizable-results` comes to the main line with this ADR as
   its evidence (recommended), or it stays out. Its Lean part (253 code lines with `Axioms.lean`)
   counts in the goal. A slice moves a list law of it to the module only when a proof of that
   slice needs it (D3), and the realizability laws stay in it. Slice 4 deletes its Lean part and
   writes into the findings the last revision that builds it.
8. **The output of a query that is not listable, and programs that read it** (D9).
   - The form:
     - (a) `Output.permitted` with the result of the default certificate; the listed forms stay
       where a listing exists today (recommended). It needs the least code.
     - (b) A form with a list of known permitted results, for example `possibleResults` over the
       default choices of the inner steps. Existential claims see more results, at the cost of a
       list in each output. The program rule below is still needed: the list is not all
       permitted results.
     - (c) `Output.unmodeled`. No new form and no program rule, but the statements of #494 that
       are modeled today become unmodeled.
   - The program rule for (a) and (b):
     - (p1) Stop: a program does not continue through the output. It needs the least code, and
       the decision procedures of programs stay. A claim about a later statement of such a
       program is no longer provable, which narrows S03 and S06 (D13, decision 13).
     - (p2) Continue over the meaning: the program continues with each result that the meaning
       of the statement permits. The claims stay provable, by hand over the meaning, and S03 and
       S06 are retained. It costs more code: the program layer reads the meaning, and the
       decision procedures of programs need a premise that no step has a `.permitted` output.
     - Recommended: (p2), because it keeps the claims that do not read the result. Under the
       scoring rule of the goal as written, both (p1) and (p2) lose S03 and S06; with the
       amendment of decision 13 (a), (p2) retains them and (p1) does not (D13).
9. **The default search limit of Level 2** (D7). Recommended: 1,000 evaluations of Level 1, as
   the default value of an argument of `check`. A client passes a larger limit or a certificate.
   Slice 2 measures the kernel time of a search at the default and reports it; the owner can
   change the default then.
10. **Level 3** (D7). Decide after slice 4, from the measured counts and the cases that Level 2
    leaves `unknown` (recommended), or plan it now as slice 5 with a budget.
11. **A newly modeled statement of a corpus that gives `DISAGREE`** (D10). The runner predicts
    the sample, and the slice stops at such a statement. The owner then chooses for its shape
    (recommended): the shape stays refused until a judge change, or a judge pull request comes
    first. The other option: the runner gives no prediction for a statement that a present flag
    would refuse, so it stays `MODEL_UNSUPPORTED`, and newly modeled statements get no
    conformance evidence.
12. **The required cases of Level 2 completeness** (D7). The cases in which each choice is
    visible or hidden with a certainty test that holds (recommended), or a wider set, for
    example the row of a group.
13. **Capability accounting and the scoring rule** (D13). Under the scoring rule of the goal as
    written, M07, M08, M10 and S04 score zero, and S03 and S06 score zero with (p1) and with
    (p2) of decision 8: 24 of 30 groups, three essential groups lost, so the goal fails. The
    goal requires an owner decision and a specification amendment before implementation.
    - (a) Amend the scoring rule of the goal (recommended). Proposed text: "A claim that one
      result is certain where SQLite permits more than one is not part of a baseline
      capability. A group is retained when such a claim is restated over the permitted results,
      or when a statement whose outcome SQLite does not fix becomes unsupported, and the rest
      of the group remains." With it, M07, M08, M10 and S04 count as retained if slice 2 shows
      the restatements. S03 and S06 count as retained with (p2). With (p1) they stay a loss,
      because (p1) also removes claims that do not read the result.
    - (b) Approve the losses under the present rule. The goal then fails unless the owner also
      changes the success threshold or the essential groups.
    - (c) Reject the losses. Slices 2 to 4 then do not start, and this ADR needs a meaning that
      keeps the present single results, not the wide meaning that decision 1 recommends.
