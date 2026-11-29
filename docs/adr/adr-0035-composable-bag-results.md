# ADR 0035: Query meaning composed over bags

Date: 2026-11-29. Status: PROPOSED. Audience: designers and reviewers.
Evidence: the [realizability experiment](../../experiments/realizable-results/README.md), with
its [Lean notes](../../experiments/realizable-results/lean/NOTES.md) and its
[native run](../../experiments/realizable-results/native/RESULTS.md); the report in
[issue 496](https://github.com/vihren-dev/belay/issues/496).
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
module. It keeps the rows of the present list evaluator as the *sample*: one answer that the
meaning permits. It adds a *listing*: the computed list of all ranked results that the meaning
permits. Two theorems connect the three. The work has two parts:

- **Part 1.** Add the missing operations and laws to the bag module.
- **Part 2.** Integrate the module in the model: the meaning of a query block, its composition
  across subqueries, the outputs, the conformance runner and the judge.

The owner's goal (2026-11-29): after the work, "we still have an evaluator which outputs a
specific answer and which we can use for conformance testing, but also we can correctly output
the set of permissible answers."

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

**No check.** These values read the order of the rows of a group, and the model gives one value
as the certain result:

- `group_concat`, `string_agg`, `json_group_array` and `json_group_object` read the order of the
  group's rows. Issue 494: over `(SELECT * FROM t ORDER BY x)` with a tie on `x` and an index on
  `(x, id DESC)`, SQLite 3.51.0 gives `4,2,3,1`, and the model gives `2,4,3,1` as certain.
- The row of a group for a bare column (`Query.groupRow`, `Aggregate.decidingRow`,
  `Query.firstRowColumns`) is the first row in source order, or the row of the deciding `min` or
  `max` (ADR 0030, D5). This is the interim single-result rule of #309. The #309 example with an
  index gives `'A'|3` without the index and no rows with it, for the same `HAVING`.
- `min` and `max` over values that compare equal but differ, and the row that they decide.

**Prediction and judge.** The conformance runner predicts the output of a query with
`statementOutput` (`M/Programs/Scripts/StatementOutput.lean`): the one list of `Query.run`. The
judge (`judge/outputs.py`) compares it with the native rows as a bag, or by the recorded tie
groups. The possible results reach only the Lean runner (`NativeOutput.fits` in `compareOutputs`,
`packages/verifier-conformance/VerifierConformance/Tooling/Conformance/`), not the judge. A `null`
output gives `MODEL_UNSUPPORTED` (`predicted_verdict` in `judge/compare.py`) when the predicted
initial state agrees with the recorded one; otherwise the verdict is `DISAGREE`. Both checks
apply only to the native record versions with outputs (`WITH_OUTPUTS` in `judge/records.py`).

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
declaration outside `M/Bags/` uses it. The module has no `flatMap`, no choice per row, no
grouping and no relation between an `ND` value and a list of its results.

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

## Decision

### D1. Three things for each query, kept apart

- **The meaning.** A proposition over ranked results, `ND (Ranked (List Value))`: the results
  that SQLite may give. It is the composition of one step for each clause (D4, D5). Each step is
  a definition over the bags and ranked rows of the module, with a type of the form
  `… → ND (Ranked β)` or `… → ND (Bag β)`. The meaning is not computed.
- **The sample.** The rows of the present list evaluator (`Query.results`), without a change:
  scan order, stable sort, first rows. It gives one specific answer for each modeled query, and
  the conformance runner predicts with it (D8). `Query.run` keeps these rows. Only its fault
  changes: the deleted checks (D5) no longer give `.may`, and the readiness check of D6 refuses
  more.
- **The listing.** A computed list of ranked results in canonical form (`Ranked.canon`), without
  duplicates, as `Output.listedResults` normalizes a list of results today.

Two theorems connect them, for every modeled query:

- **Sample theorem.** Some result `r` of the meaning permits the sample list:
  `∃ r, meaning r ∧ r.arrange sample`.
- **Listing theorem.** A ranked result is in the listing exactly when it is the canonical form of
  a result of the meaning: `r ∈ listing ↔ ∃ r', meaning r' ∧ r'.canon = r`. The listing has no
  duplicates (`listing.Nodup`).

The output of a query is `Output.ofResults` of the listing. `Query.possibleResults` and its
construction at the end of the outermost query are deleted. The sample is a result that the
meaning permits, not a claim that SQLite gives it: for the flattened LIMIT, SQLite never gives
the sample `2, 3` (Context).

### D2. The meaning follows what SQLite documents

The meaning is the wide meaning: it permits each result that the SQLite documentation permits.

- **Order.** An ORDER BY gives order only to the rows of its own query block. That block's
  OFFSET and LIMIT, a scalar subquery that reads the first row, and the outermost result read
  it.
- **Sources read bags.** A derived source, a CTE, a view and a compound term pass their rows to
  the outer block as a bag (`Ranked.toBag`), also when they have an ORDER BY.
- **No order from plans.** The pairing order of a join and the order of the groups of GROUP BY
  are not orders of the result.
- **Values that read an order take each permitted order.** `group_concat`, `string_agg` and the
  JSON group aggregates take each arrangement of the group. `min` and `max` give each value
  among the values that compare equal to the result. DISTINCT, `UNION`, `INTERSECT` and `EXCEPT`
  keep each permitted row of a set of equal rows (`Bag.distinct`).
- **The row of a group.** The meaning permits each choice that the documentation of
  [bare columns](https://sqlite.org/lang_select.html#bareagg) permits. An aggregate call with
  `FILTER` is outside the modeled subset: the text frontend refuses it
  (`packages/belay-sqlite-text/Belay/Sqlite/Frontend/Grammar/Queries.lean`).
  - Without a `min` or `max` call in the query, all result columns read one row of the group,
    any row: "all such expressions are evaluated for the same row".
  - With one or more `min` or `max` calls, each bare column (a column of the source that an
    expression reads outside an aggregate) reads its own row, chosen independently. So `a + b`
    can read `a` and `b` from different rows; two references to `a` read the same row. It is a
    row at which one of the calls has its minimum or maximum. With tied extrema, it is any of
    the tied rows. With two or more calls, it is such a row of any of the calls. The
    documentation says that the choice can differ between the bare columns of one query.
  - When the operand of a call is NULL on every row of the group, each row of the group counts
    as a row of that call.
  - With a deciding call, a result column of `Query.firstRowColumns` reads the value of its
    grouping term on its own row of the group, any row, chosen independently of the other rows.
    So the result `1.0` and `1` of `SELECT a+0, a+0, max(n) ... GROUP BY 1` (ADR 0030 D5) stays
    permitted. Without a deciding call, `Query.firstRowColumns` is empty, and the shared row of
    the first item applies to all result columns.
  - A `HAVING` condition reads its own row of the group, any row, chosen independently: the
    documentation says that it "is evaluated with respect to an arbitrarily selected row". An
    `ORDER BY` expression follows the rule of a result column; the documentation names no row
    for it.

  The sample is one of these choices. The evaluator reads the first row of the group, or, with
  a deciding call, the first row at which the call has its result, or the last row when its
  operand is NULL on every row (ADR 0030 D5).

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
    example a correlated subquery for each outer row, or a pick for each group.
  - `Bag.groupBy`: the bag of groups of a bag, each group a key and a bag of rows, under an
    equivalence that the caller gives.
  - `Bag.pick : Bag α → ND α` (one member) and emptiness, if a proof needs them as names (owner
    decision 5).
- **Relations on `ND`.**
  - `ND.Certain m := ∃ a, m = pure a`.
  - `ND.Lists m xs := ∀ a, m a ↔ a ∈ xs`: the list `xs` has exactly the results of `m`. It is
    closed under `pure`, `map`, and `bind` with `List.flatMap`. Listings compose by this law.
  - Inclusion `m₁ ≤ m₂ := ∀ a, m₁ a → m₂ a`, with a monotonic `bind`.
  - Sample lemmas: a result of `m` and a result of `f a` give a result of `m >>= f`, and each
    choice step permits the result of its list function on a list of the rows. Examples: LIMIT
    permits the first `n` rows, and DISTINCT permits the first row of each class.
- **List laws from the experiment.** A list law of the experiment
  (`experiments/realizable-results/lean/`), for example `stableSort_of_pairwise` or
  `exists_perm_take_eq`, moves to the module only when a named sample or listing proof of slices
  3 to 5 needs it, in the slice of that proof. The realizability laws (`observed_*`,
  `forgetful_not_realizable`) stay in the experiment.

Each new enumeration has an `ND.Lists` law against its meaning, as ADR 0034 D3 required for the
enumerations of that ADR. The module does not get `Ranked.filter` or a law for a window of a
window: no step of D4 or D5 needs them.

### D4. Part 2: the meaning of one query block

The meaning of a query block is the composition of these steps. The table gives, for each
clause, the present list function and the choice that the step adds.

| Clause | List evaluator today | Step of the meaning | Choice that it adds |
| --- | --- | --- | --- |
| FROM table | `Table.scanRows` | `Bag.ofList` of the rows | none |
| Joins | `joinRows`, `joinRow` | `Bag.product`, `Bag.flatMap` | none (pairing order is gone) |
| WHERE | `filtered` | `Bag.filter` | none |
| GROUP BY | `queryGroups` | `Bag.groupBy` | none (group order is gone) |
| Aggregates | `Aggregate.eval` | a function of the bag; `Bag.aggregate` for order-reading ones | each arrangement of the group |
| Group row | `Query.groupRow`, `Aggregate.decidingRow`, `Query.firstRowColumns` | a pick from a bag of rows of the group for each reader of D2 | each permitted row |
| HAVING | inside `records` | `Bag.filter` of the groups | none |
| DISTINCT | `distinctRecords` | `Bag.distinct` | which row of a class stays |
| Compound | `CompoundOperator.combine` | `++`, `Bag.distinct`, `Bag.filter` | which row of a class stays |
| ORDER BY | stable sort in `Query.results` | `Ranked.rank` | none |
| OFFSET, LIMIT | `drop`, `take` in `Query.results` | `Ranked.window` | which rows of a cut group |
| Result columns | inside `records` | `Ranked.map` | none |

**Groups.** An aggregate query without GROUP BY has exactly one group, also over no rows, as
`queryGroups` has today: `SELECT count(*) FROM t` over an empty table gives one row, `0`. The row
of that empty group is the empty source row of the evaluator (`group.headD []`), not a pick. With
GROUP BY, no rows give no groups.

An order-free aggregate, such as `count` or an integer `sum` without overflow, is a function of the
bag; `Bag.aggregate_of_perm` gives it from the list function. A REAL `sum`, `total` and `avg`
fold their values in the order of the rows (`Summation.lean`, ADR 0034 probe P7), so they are
order-reading aggregates too. The steps that read SQL values (comparisons, collations, the sort
keys of `compareSort`) take them as arguments, as `Ranked.rank` takes its order today.

### D5. Composition across queries

- **Sources.** A derived source, a CTE, a view and a compound term are the bind of the inner
  meaning, followed by `Ranked.toBag`.
- **Expression subqueries.** A scalar subquery, `IN` and `EXISTS`, also correlated ones, keep the
  present form. The expression evaluator stays a deterministic function of an evaluation context:
  `EvalContext.subqueries index outer` gives the rows of subquery `index` for the values `outer`
  of an outer row (ADR 0018, D1). So expressions do not become `ND`-valued, and the laws of the
  expression evaluator stay. The meaning quantifies over the contexts with these answers:
  - An uncorrelated subquery has one answer for the whole statement, a list that its meaning
    permits. The context gives that answer for every outer row, as `EvalContext.RowFree` states
    for all subqueries of a context. SQLite evaluates such a subquery once and reuses the result
    ([lang_expr](https://sqlite.org/lang_expr.html#cosub), ADR 0034 probe P10).
  - A correlated subquery has an answer for each outer row: a list that its meaning permits over
    the outer cells that it reads.
  - A subquery is correlated when one of its column references, also in a nested subquery,
    reads a cell of an outer row. `Query.outer` is not this test: it is the number of cells of
    the queries around the subquery (`SubqueryShapes.outer` in
    `M/Queries/Select/SubqueryShapes.lean`), also when the subquery reads none of them. Slice 5
    decides correlation from the column references.
- **Known limit.** One context gives one answer for each subquery and values of an outer row. So
  two calls of the same correlated subquery for the same outer row read the same rows, and so
  do two outer rows with the same values. Two uses of one CTE are different subqueries, because
  resolution copies a CTE for each use (`M/Queries/Select/CommonTableCopies.lean`), so they
  choose independently. This permits more than ADR 0034 probe P9 shows, where SQLite
  materializes the CTE once.

The flags `firstCertain`, `rowsCertain`, `sourceCertain`, `Query.windowCertain`, `certainCut`,
`Query.distinctCertain` and `CompoundOperator.keepsCertain`, and the `.may` faults that only they
cause, are deleted from the query path. `EvalContext.Quiet` loses its two certainty conjuncts.
"Certain" becomes the proposition `ND.Certain`, proved where a proof needs it. The statements
that are unmodeled today only because of a flag (Context) become modeled.

**Writes keep their refusals.** `Resolved.Query.productions` and `Query.productionOver`
(`M/Schema/Rows/InsertSelectSource.lean`) read `Query.source` and `Query.run`: a source with a
fault gives no production, and a run with the fault `.none` gives its rows to the write. So the
deletion of a check also changes `INSERT … SELECT`. Each slice that deletes a check from the
query path keeps it as a check of the write path. A source query is accepted for a write only
where it is accepted today, and a statement that is refused today stays refused.

### D6. Failures

The meaning is defined for a run without a fault. A failure that can depend on a choice stays
unmodeled: the `.may` faults of real fallible calls stay, for example the softened faults of a
subquery (`Query.subqueryRun`) and a JSON call that may fail. The module has no error type, and
this ADR adds none to it.

A query whose failure depends on the permitted order is unmodeled: one order fails and another
does not, or two orders fail with different errors. An example is an integer `sum` over
`MAX_INT, 1, -1` (ADR 0034 probe P16): one order overflows, and another gives
`9223372036854775807`. Today `Query.fails` reads only the groups of the sample order, so the model
gives the outcome of that order, a failure or a value, as certain. The readiness check must
refuse such a query. It may refuse more, as a conservative check. This can make a statement that
is predicted today unsupported. For a query whose failure depends on the order, that is a
correction: the prediction of today gives one outcome as certain where SQLite can give another.
A failure that the model gives as certain today (the fault `.must`, the overflow or the mismatch
of `Query.run`) stays certain when every permitted order gives it with the same error, for
example the overflow of `sum` over `MAX_INT, 1`. A `.may` fault, such as that of a JSON call that
may fail, stays unmodeled (the paragraph before). If the check refuses a statement that is predicted
today and whose failure does not depend on the order, the slice stops for an owner decision
(D8).

### D7. Outputs for users

- **Constructors.** `Output` keeps its constructors. `Output.rows` and `Output.oneOf` come from
  the listing with `Output.ofResults`. The listing is exact and has no bound.
- **The sample.** The sample stays available as the evaluator's function (`Query.results`).
- **Proofs.** Proofs do not evaluate the listing. `Resolved.Query.returnsResult_possible` and
  `Run.send_returnsResult_select` are restated over the meaning: the output returns a result
  with `P` exactly when each result of the meaning, in canonical form, has `P`. The rules of
  `sql_select` are restated as laws of the steps of D4.
- **Size.** A listing can be large by its nature. `group_concat` over `n` different values has
  `n!` results. `SELECT x FROM (SELECT x FROM d LIMIT 5) WHERE x > 0` over the values 1 to 5 and
  five zeros has 32 results (#309), and `2^n` for `n` values and `n` zeros. A claim about such a
  query uses the laws, not `decide` over the output.
- **Programs.** `query` keeps its rule of ADR 0034 D7: one list that the output permits.

### D8. Conformance and the judge

- **Prediction.** The predicted output of a query that completes keeps the sample list and gains
  the listed results as an extra field. The predicted output of a query that fails (the column
  names and no rows) keeps its form of today and its comparison of today.
- **Judge rule.** The judge counts the different listed results; the listing has no duplicates
  (D1). When the model lists one result, the rule of today applies: the sample against the native
  rows, as a bag or by the recorded tie groups. When it lists more than one, the native rows must
  be a list that one listed result permits. `matches_groups` in `judge/outputs.py` has a check of
  the same form for the recorded tie groups.
- **Field required.** The judge rejects the predicted output of a query that completes when it
  has no listed results. Like the comparison of outputs, the rules apply only to the native
  record versions in `WITH_OUTPUTS`.
- **Limit.** The runner gives no prediction for an output (`null`) when an upper bound of the
  number of listed results is above a limit. With a record version in `WITH_OUTPUTS` and the
  same initial state, the verdict is then `MODEL_UNSUPPORTED` (Context). The runner computes
  the bound before it lists the results. The slice fixes the limit from a measurement of the
  runner.
- **Order of the pull requests.** The runner change that writes the listed results comes first,
  under the present judge and lock. The judge reads only `columns`, `rows` and `changes` of a
  predicted output (`compare_outputs` in `judge/compare.py`, `matches_output` in
  `judge/outputs.py`), so the extra field does not change a verdict. Then one judge pull request,
  with a new `integrity/judge.lock.json` and the owner's approval (ADR 0011 and the rules for
  development claims in `CLAUDE.md`), adds the rule for several listed results and requires the
  field. It merges before slice 3, the first slice that makes new statements modeled. The
  reason: for a newly modeled statement, the sample can differ from the native rows while the
  model is correct (the flattened LIMIT), and the rule of today then gives `DISAGREE`.
- **Stability.** The sample part of a prediction does not change in any slice, because the rows
  of the evaluator do not change. One exception: a statement whose failure depends on the order
  becomes unsupported (D6), as a correction. The listed results of a
  statement modeled today can grow, for example the arrangements of `group_concat`. A listed
  result permits the sample (sample and listing theorems), and a native result that agrees with
  the sample today is expected to be permitted too. So, apart from the exception, the verdicts
  of the corpora should not change, and each slice checks this (D10). If the limit makes an
  output `null` that is predicted today, the slice stops for an owner decision. New predictions
  appear only for newly modeled statements.
- **One-sided evidence.** Issue 495 stays open. Where the model lists more than one result, the
  check is one-sided: a model that lists too many results passes. Where the model lists one
  result, the check through the sample stays as strong as today. Part A of the experiment is
  not a check of the model (Not decided here).

### D9. Slices

One task file and one status file cover the slices. Each commit that changes what a user sees
updates `docs/semantic-subset.md` and the user documentation in the same commit.

| Slice | Content |
| --- | --- |
| 1 | The additions to the bag module (D3). No other change. |
| 2 | The prediction format and the judge rule (D8): the runner change that writes the possible results of today as the listed results, then the judge pull request with its lock. Slice 3 replaces the possible results with the listing. |
| 3 | One block over table sources (D4): the meaning, the listing, the sample and listing theorems, `Output` from the listing, the order-reading values (#494 within one block, the group row of #309), the deletion of `Query.possibleResults` and of `Query.distinctCertain` from the query path, the readiness check for orders that fail (D6), the restated bridge laws and `sql_select` rules (D7). The mutants of `conformance/possible_result_mutants.py` target the new definitions. |
| 4 | Derived sources, CTEs, views and compound terms (D5): the nested LIMIT becomes modeled; `sourceCertain`, `keepsCertain` and their rules are deleted from the query path. |
| 5 | Expression subqueries (D5): the quantified contexts; `firstCertain`, `rowsCertain`, `windowCertain` and `certainCut` are deleted from the query path. |

Slice 2 can run in parallel with slice 1. Its judge pull request merges before slice 3.

### D10. What each slice shows

- **Slice 1.** The module builds with no `sorry`, and the import test of ADR 0034 D2 passes. Small
  examples, decided by `decide +kernel`, show each new operation and each new enumeration, and
  each enumeration has its `ND.Lists` law. The predictions and the verdicts do not change.
- **Slice 2.** A runner test checks that the predicted output of each query that completes has
  the listed results, and a test shows that an output over the limit is `null` and gives
  `MODEL_UNSUPPORTED` for a record version in `WITH_OUTPUTS` with the same initial state. The
  judge tests cover one listed result with the rule of today, several listed results with a
  native list that one of them permits and with one that none permits, and the rejection of an
  output without the field. The verdict of each corpus does not change.
- **Slice 3.** The sample and listing theorems hold for every query block over tables. Kernel
  examples show the outputs of `group_concat` over a tie, of a bare column whose group has rows
  that compare equal and differ (the #309 example), and of DISTINCT under `NOCASE`. Authored
  conformance cases, recorded from native SQLite, cover each newly modeled shape, the #309 index
  example and an indexed tie. The re-targeted mutants are killed. The verdict of each corpus is
  the same as at the start of the slice, except for the statements of D6, which the slice lists
  (D8).
- **Slice 4.** The theorems hold for nested blocks. Authored cases cover the nested LIMIT of #309,
  the flattened LIMIT, an ORDER BY in a derived source with an outer `group_concat` (#494), and
  `UNION` under a collation.
- **Slice 5.** The theorems hold with expression subqueries. Authored cases cover a scalar
  subquery and an `IN` subquery over a tie, correlated and uncorrelated. A kernel example shows
  that an uncorrelated subquery in a query over another table, with outer cells in scope, has
  one answer for all outer rows.

Each authored case has a test timeout, as the repository requires. Each slice ends with
`just test-full`, `just verdict` and the mutant tests that it changes.

### D11. Line budget

The last recorded count of the simplification goal is 102,024 code lines (ADR 0034 milestone,
a local count with scc 3.7.0). The goal is at most 45,000.

These are estimates, not measurements:

- **Module.** +500 to +700 code lines for the operations, the `ND` relations, the enumerations,
  their laws, and the list laws that the proofs need (D3).
- **Integration.** About +1,000 to +2,000 code lines net, after the deletion of the flags, their
  rules and `Query.possibleResults`. The experiment needed 242 code lines for the block, the
  aggregate and the nested theorems over its own small evaluator. The model has more clauses
  and the bridge laws of the surface. ADR 0034 measured 1,952 lines against an estimate of 770
  to 1,020, so this estimate can also be low.

Slices 1 and 3 record measured counts with the counter of the goal, as ADR 0034 D10 did. If
slice 3 ends above its part of the estimate, the work stops for an owner decision (owner
decision 6).

## Consequences

- **The model says what SQLite permits inside a query.** A step that reads an order SQLite does
  not promise gives each permitted result, not one result as certain. #494 and the group row of
  #309 are corrected.
- **More statements are modeled.** The statements that the certainty flags refuse today get
  outputs, and the flags and their laws are deleted.
- **One answer stays.** The rows of the sample evaluator do not change, so the runner keeps one
  prediction for each output. The predictions of today do not change, except that a statement
  whose failure depends on the order becomes unsupported (D6).
- **Two-sided theorems.** The listing theorem bounds the listed results from both sides against
  the meaning, for every modeled query. The conformance evidence stays one-sided where the model
  lists more than one result (#495).
- **Claims become weaker where SQLite is free.** A claim that reads a value of `group_concat` or a
  bare column over a group with different rows stops being provable as a single value. It is
  restated for each permitted value.
- **Large outputs.** An output can list many results. The surface proves claims with the laws of
  the steps, and the runner limits its predictions.
- **A judge change.** The judge gets a second rule and requires the listed results, in one pull
  request with its lock, after the runner writes the field.

## Alternatives considered

**Keep the bags at the end and add more checks.** Each order-reading value would get a certainty
check, as `distinctCertain` today. This does not correct #494 for queries that are modeled
today: the check would make them unmodeled. Each new shape needs a new check, and no theorem
says that the checks are complete.

**One evaluator over a choice monad.** The evaluator could be written once over a monad with a
reorder at each point where SQLite is free, and run with the identity monad for the sample, `ND`
for the meaning and lists for the listing. The sample theorem would hold by construction. But each
reorder is a permutation, so the meaning and the listing would go over arrangements: `n!` lists
where one bag suffices. The laws that users prove with are the laws of bags, not of
permutations.

**A meaning or a sample that follows SQLite's plans.** The meaning could permit only the
results that SQLite realizes, or the sample could apply the flattener. Both need a model of the
planner: indexes, the flattener, the deletion of an ORDER BY in a subquery. #496 shows two places
where the list evaluator and SQLite differ (an index, a flattened LIMIT), and each SQLite release
can change them. A new sample also changes predictions of statements that are modeled today.

**A third `Output` form for large choices.** `Output` could get a form "one permitted result, and
others exist" (the #309 proposal). The output would then depend on a size bound, and a claim
over such an output would be unprovable. The sample function already gives one answer.

**`ND`-valued expressions.** The expression evaluator could give `ND Value`. Each expression law
would then be a law of `ND`, and every proof that reads an expression would change. D5 keeps the
expressions deterministic over a context.

## Not decided here

- **Writes that read the order of a query.** A meaning for `INSERT … SELECT` and the writes with
  an order (`Resolved.Query.productions`, `Table.accessOrders`, `Query.totallyOrdered`). They keep
  their rules and their refusals (D5).
- **Issue 495.** The one-sided evidence, and whether realizability (Part A) becomes a check of the
  model.
- **The claim-proof tactic** of the pilot record of #488.
- **ORDER BY and FILTER inside aggregates, and window functions.** The restrictions stay.
- **Narrowing a slack source.** Each one needs native evidence and its own decision (D2).
- **Shared choices.** Whether two uses of one CTE share one choice (D5, known limit).

## Owner decisions

None of these is decided yet.

1. **The meaning.** The wide meaning that follows the documentation (D2, recommended), or a
   realizable meaning that follows SQLite's plans.
2. **The sample.** The present evaluator, a result that the meaning permits (D1, recommended), or
   a sample that follows SQLite's transformations, such as the flattener.
3. **The judge.** A second judge rule for outputs with more than one listed result, in one judge
   pull request after the runner writes the listed results and before the slices that model new
   statements (D8, recommended), or no judge change, and the newly modeled statements stay
   without a prediction.
4. **Large outputs.** An exact `Output` and a runner limit for predictions (D7, D8, recommended),
   or a third `Output` form for one permitted result of a large choice.
5. **`pick` and emptiness.** As primitives of the module, or derived (recommended): the module
   already has membership of a bag and `Bag.card`, so `Bag.pick b` is `fun a => a ∈ b` and
   emptiness is `b.card = 0`, each in one line, with the present laws. Slice 3 adds a primitive
   only if a proof shows the need.
6. **Line budget.** Accept the estimate of D11, about +1,500 to +2,700 code lines for the whole
   work, with a stop for an owner decision if slice 3 ends above its part (D11, recommended), or
   fix a lower budget and narrow the slices.
7. **The experiment.** `experiments/realizable-results` comes to the main line with this ADR as
   its evidence (recommended), or it stays out. Its Lean part (253 code lines with `Axioms.lean`)
   counts in the goal. A slice moves a list law of it to the module only when a sample or
   listing proof of that slice needs it (D3), and the realizability laws stay in it. Slice 5
   deletes its Lean part and writes into the findings the last revision that builds it.
