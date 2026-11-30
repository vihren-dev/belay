# ADR 0035: Query meaning composed over bags

Date: 2026-11-29. Status: PROPOSED. Audience: designers and reviewers.
Changed 2026-11-30 after the owner's decisions of that day (Owner decisions) and three reviews:
the ADR decides contracts and leaves the analysed rule of each step to the record.
Evidence (local analysis, not evidence in the sense of ADR 0011): the
[realizability experiment](../../experiments/realizable-results/README.md) and the report in
[issue 496](https://github.com/vihren-dev/belay/issues/496); the
[membership-check record](../records/membership-check-composability.md) with its
[scripts](../../experiments/membership-check/README.md).
Related: [issue 309](https://github.com/vihren-dev/belay/issues/309) (results that depend on
the plan), [issue 494](https://github.com/vihren-dev/belay/issues/494) (`group_concat` over an
ordered subquery), [issue 495](https://github.com/vihren-dev/belay/issues/495) (one-sided
evidence), [ADR 0034](adr-0034-bag-results.md),
[ADR 0030](adr-0030-conditional-creation-and-expression-grouping.md) D5,
[ADR 0018](adr-0018-surface-sql.md) D1,
[ADR 0011](adr-0011-product-trust-and-development-integrity.md), the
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
given result is permitted. Part 1 adds the missing operations to the bag module and a generic
certificate module (D3, D8); Part 2 integrates them in the model (D4 to D9).

The owner's goal (2026-11-29): after the work, "we still have an evaluator which outputs a
specific answer and which we can use for conformance testing, but also we can correctly output
the set of permissible answers." The owner's clarification (2026-11-30): the purpose is to
*reason about* the set of permitted results, not to output it. A list of all permitted results
can have `n!` members, for example the arrangements of `group_concat` over `n` different values.

## Context

### The model at the revision of this ADR

All paths in this section are in `packages/belay-sqlite-model/Belay/Sqlite/Model/` (M).

**One list through all stages.** The evaluator reads each table in scan order (`Table.scanRows`),
joins in written order (`joinRows`), filters (`filtered`), groups (`queryGroups`), evaluates
aggregates over the list of each group (`Aggregate.eval`), reads the group's row
(`Query.groupRow`), keeps the first of equal rows for DISTINCT (`distinctRecords`) and compound
operators (`CompoundOperator.combine`), sorts with a stable sort, and cuts the window
(`Query.results`). Each stage gives one list.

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
no source rows (`M/Schema/Dispatch/QueryFunctions.lean`); the statement is not ready
(`M/Schema/Dispatch/StatementStep.lean`) and its output is `Output.unmodeled`. Examples: the
nested LIMIT of #309, a scalar subquery `(SELECT v FROM t ORDER BY k LIMIT 1)` with a tie on `k`
between different values of `v`, and `SELECT DISTINCT c` or `UNION` under `COLLATE NOCASE` over
`'a'` and `'A'`. The checks compare values that the sample order computed, so they do not see a
choice inside an inner value, such as an aggregate under a window (reasoned, not tested).

**No check.** These values read an order that SQLite does not promise, and the model gives one
value as the certain result:

- `group_concat`, `string_agg`, `json_group_array` and `json_group_object` read the order of the
  group's rows. Issue 494: over `(SELECT * FROM t ORDER BY x)` with a tie on `x` and an index on
  `(x, id DESC)`, SQLite 3.51.0 gives `4,2,3,1`, and the model gives `2,4,3,1` as certain.
- `sum`, `total` and `avg` can read the order when an input is *double-class*: `Value.sumInput?`
  (`M/Queries/Evaluation/Summation.lean`) makes it a double (a REAL, a BLOB, or a TEXT that does
  not convert to an integer). Whether `sum` fails can depend on the order (D6). The record
  (correction 2) shows cases.
- `min` and `max` over values that compare equal but differ give one of them; with an index,
  SQLite 3.51.0 gave another tied member of `max(x)` than without one (local probe `p3.sql`).
- The row of a group (`Query.groupRow`, `Aggregate.decidingRow`, `Query.firstRowColumns`) is the
  first row in source order, or the row of the deciding `min` or `max` (ADR 0030, D5), the
  interim rule of #309. `resolveQueryBodyTraced` (`M/Queries/Select/QueryBodyTraced.lean`)
  refuses bare columns (`.bareColumn`), so the row changes a result only through the grouping
  terms, for example over `'a'` and `'A'` under `NOCASE`.

**Prediction and judge.** The conformance runner predicts the one list of `Query.run`
(`statementOutput`, `M/Programs/Scripts/StatementOutput.lean`). The judge (`judge/outputs.py`)
compares it with the native rows as a bag, or by the recorded tie groups; the possible results
reach only the Lean runner (`NativeOutput.fits`). A `null` output gives `MODEL_UNSUPPORTED` when
the predicted initial state agrees with the recorded one, and `DISAGREE` otherwise
(`predicted_verdict` in `judge/compare.py`). Each of the 59 corpora in `judge/claims.json` forbids
`DISAGREE`.

**Proofs.** `Resolved.Query.returnsResult_possible`
(`M/Tooling/Counterexamples/SelectExecutionRule.lean`): an output of `Output.ofResults` returns a
result with `P` exactly when each result in `possibleResults` has `P`.
`Run.send_returnsResult_select` lifts it to a script run, and the rules of `sql_select`
(`packages/belay/Belay/Sqlite/Queries/Automation/SqlSelectRules.lean`) are laws of the members of
`possibleResults`.

**The bag module.** `M/Bags/` (1,818 code lines, scc 3.7.0) has `ND`, `Bag` with `map`, `filter`,
`++`, `product`, membership, `Bag.arrange`, `Bag.take`, `Bag.aggregate` and `Bag.distinct`,
`Ranked` with `rank`, `window`, `toBag` and `canon`, and enumerations such as `windowResults`. It
has no `flatMap`, no choice per row and no grouping. `tests/model_bag_imports_test.py` checks with
`lean --deps` that its files import only `Init` and each other.

### The experiment (#496)

The experiment (`experiments/realizable-results/`, local runs, not evidence in the sense of
ADR 0011) tests the idea that each result that a bag meaning permits is the output of SQLite on
some stored order of the rows.

- **Part A, in Lean** (242 code lines, axioms `propext`, `Classical.choice`, `Quot.sound`). For
  one block, an order-dependent aggregate over a block, and an inner block without ORDER BY under
  any outer block, the lists that the meaning permits are exactly the outputs of a list
  evaluator over all stored orders (`observed_*`). An inner block with ORDER BY can lose this
  property (`forgetful_not_realizable`).
- **Part B, native** (SQLite 3.46.0, 3.51.0 and 3.53.4; 18 shapes on tables without indexes).
  SQLite gave the output of the list evaluator on a stored order, except with an index (tied
  rows in index order) and for `SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x` over the
  stored rows 3, 2, 1, where SQLite merges the subquery and gives `1, 2`. The bag meaning
  permits both.

**Slack.** For these queries, a bag meaning permits more results than the tested builds gave:

| Query | Permitted | Realized |
| --- | ---: | ---: |
| `SELECT * FROM a, b LIMIT 2` (3 x 3 rows) | 72 | 18 |
| `SELECT k FROM g GROUP BY k LIMIT 1` (3 keys) | 3 | 1 |
| `SELECT * FROM (SELECT * FROM a ORDER BY v)` | 6 | 1 |
| `SELECT * FROM (SELECT v FROM a ORDER BY v), b` | 362,880 | 36 |
| `group_concat` over an ordered subquery, order forgotten | 744 | 16 |
| `SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x` (four tables) | 31 | 4 |

The sources are the pairing order of a join, the order of the groups, the ORDER BY of a
subquery (moved or deleted by `select.c` 3.51.0, comment on #309) and the point at which the
LIMIT of a merged subquery applies. The SQLite documentation promises none of these orders.

### The membership-check record

The [record](../records/membership-check-composability.md) analyses how the model can check that
one given result is permitted without a list of all permitted results: the certificate of each
step that chooses (its table "Tool 1"), decoders of visible choices (2a), compact descriptions
and closed formulas for hidden choices (2b, 2c), certainty tests, and shapes that contain a
known hard problem (2d). Each rule is tested by brute force on small cases (local runs) or
marked as reasoned. It is non-binding input: this ADR decides the contracts (D4, D6, D7), and
the slice that integrates a step defines the exact rule of that step and checks it by its law.

## Decision

### D1. Three things for each query, and two theorems

- **The meaning.** A proposition over ranked results, `ND (Ranked (List Value))`: the results
  that SQLite may give. It is the composition of one step for each clause (D4, D5), each a
  definition over the bags and ranked rows of the module. The meaning is not computed and has no
  error; D6 says on which queries it gives the output.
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
  result (P8) is not part of a certificate: a ranked result keeps each tie group as a bag.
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

The sample is a result that the meaning permits, not a claim that SQLite gives it: for the
flattened LIMIT over the stored rows 3, 2, 1, the tested builds gave `1, 2`, not the sample
`2, 3` (Context). A list of all permitted results
is not required. The present listing of the outermost window, `Query.possibleResults`, stays
only where it is exact (D9).

### D2. The meaning follows what SQLite documents

The meaning is the wide meaning: it permits each result that the SQLite documentation permits.

- **Order.** An ORDER BY orders only the rows of its own block, for that block's OFFSET and
  LIMIT, a scalar subquery that reads the first row, and the outermost result.
- **Sources read bags.** A derived source, a CTE, a view and a compound term pass their rows to
  the outer block as a bag (`Ranked.toBag`), also when they have an ORDER BY.
- **No order from plans.** The pairing order of a join and the order of the groups of GROUP BY
  are not orders of the result.
- **Values that read an order take each permitted order.** An aggregate call whose list
  function can give different values on different arrangements of its group takes each
  arrangement, each call independently (D4). `min` and `max` give each value among the values
  that compare equal to the result. DISTINCT and `UNION` keep each permitted row of a set of
  equal rows (`Bag.distinct`). `INTERSECT` and `EXCEPT` keep a row of the left operand (D4).
- **The row of a group.** Each reader of the row of a group (each result column, the `HAVING`
  condition, each `ORDER BY` term) reads the grouping terms on a row of the group that it
  chooses, independently of the other readers. The documentation says that such an expression
  "is evaluated with respect to an arbitrarily selected row" of the group, and ties only bare
  columns to the row of a `min` or `max` call, so a deciding call does not narrow this choice.
  This is an interpretation; no recorded case shows SQLite outside it. So the result `1.0`
  and `1` of `SELECT a+0, a+0, max(n) ... GROUP BY 1` (ADR 0030 D5) stays permitted. An aggregate
  call with `FILTER` is outside the subset: the text frontend refuses it
  (`packages/belay-sqlite-text/Belay/Sqlite/Frontend/Grammar/Queries.lean`).

The wide meaning permits results that the tested SQLite builds never gave (the slack table). This
ADR accepts that: the documentation permits them, and a later SQLite build or another plan can
give them. Each step is one definition, so a later decision can narrow one step, with native
evidence, without a change to the other steps.

This decision ends the interim single-result rule of #309 and ADR 0030 D5, and corrects #494.

### D3. Part 1: additions to the bag module

The module stays pure: its files import only the Lean core library and other files of
`M/Bags/`, it has no error type, and it has no SQL types. It gets:

- **Operations.**
  - `Bag.flatMap : (α → Bag β) → Bag α → Bag β`, for joins.
  - `Bag.traverse : (α → ND β) → Bag α → ND (Bag β)`: an independent choice for each row, for
    example a pick for each group.
  - `Bag.groupBy : (α → α → Bool) → Bag α → Bag (Bag α)`: the non-empty groups of a bag under
    an equivalence that the caller gives, the bag form of `groups`
    (`M/Queries/Evaluation/QueryEval.lean`). A group has no key: a reader of the grouping values
    reads them on a row of the group (P6). Its laws need an equivalence; the comparison of the
    grouping terms under their collations is one.
  - `Bag.pick : Bag α → ND α` (one member) and emptiness, if a proof needs them as names (owner
    decision 5).
- **Relations on `ND`.** `ND.Certain m := ∃ a, m = pure a`; inclusion
  `m₁ ≤ m₂ := ∀ a, m₁ a → m₂ a` with a monotonic `bind`; and sample lemmas: a result of `m` and
  of `f a` give a result of `m >>= f`, and each choice step permits the result of its list
  function on a list of the rows.
- **List laws from the experiment** (`experiments/realizable-results/lean/`), for example
  `exists_perm_take_eq`, move to the module only in the slice of a proof that needs them. The
  realizability laws (`observed_*`, `forgetful_not_realizable`) stay in the experiment.

The module gets no new enumeration and no relation `ND.Lists` between an `ND` value and a list.
The one listing that stays, the outermost window (D9), uses `windowResults` and
`mem_windowResults` (`M/Bags/WindowResultsLaws.lean`).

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
| Aggregates | `Aggregate.eval` | one of three forms (Aggregate steps) | an arrangement of the group for each call of the form `Bag.aggregate` (P4); a member of the extremum class for each `min` and `max` call (P5) |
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

**Aggregate steps.** The step of an aggregate call has one of three forms. It is a function of
the bag when a law shows that its list function gives the same value on each permutation of the
group (`Bag.aggregate_of_perm`, `M/Bags/Choice.lean`). Otherwise it is `Bag.aggregate` over an
arrangement that P4 chooses; this form is exact also when each arrangement gives the same value,
so the choice of the form changes proofs and the certainty test, not the meaning. For `min` and
`max`, the step gives the extremum class (the values that are not NULL and compare equal to the
extremum, or NULL when there is none), and P5 picks one member. Slice 2 gives each aggregate its
form and proves its law. The record (correction 2, `search7.py`) gives analysed input for `sum`,
`total` and `avg`.

The steps that read SQL values (comparisons, collations, the sort keys of `compareSort`) take them
as arguments, as `Ranked.rank` takes its order today.

**`INTERSECT` and `EXCEPT`.** The meaning keeps the row of the left operand of each class, as
`CompoundOperator.combine` and `CompoundOperator.keepsCertain` do. `EXCEPT` removes each class
that the right operand has. Whether SQLite can give the right member of a class for `INTERSECT`
is open (Not decided here).

**Certainty tests.** Each step that chooses gets a decidable test with this law: when the input
of the step is certain and the test holds, each valid choice gives the same output. A test may be
conservative (fail where each choice gives the same output). A test is correct when its law
holds, so this ADR fixes no formula; the slice that integrates a step defines its test and proves
the law, with the record (2a, 2c) as input. The output includes the JSON flag of a value
(`Expr.givesJson`): reasoned, not tested, two TEXT values `{}`, one with the flag, give
`[{},"{}"]` or `["{}",{}]` under `json_group_array`, and `json_extract(j, '$.a')` gives `{}` with
the flag for an object and without it for a text. D9 uses the tests to select the output form,
and D7 uses them in the membership check.

### D5. Composition across queries

- **Sources.** A derived source, a CTE, a view and a compound term are the bind of the inner
  meaning, followed by `Ranked.toBag`. The certificate of the outer query contains the
  certificate of the inner query.
- **Expression subqueries.** A scalar subquery, `IN` and `EXISTS`, also correlated ones, keep the
  present form: the expression evaluator stays a deterministic function of an evaluation
  context, and `EvalContext.subqueries index outer` gives the run of subquery `index` for the
  values `outer` of an outer row (ADR 0018, D1). The laws of the expression evaluator stay.
- **Their meaning** quantifies over the contexts whose answers the inner meanings permit:
  - An uncorrelated subquery has one answer for the whole statement, as `EvalContext.RowFree`
    states for all subqueries of a context. SQLite evaluates such a subquery once and reuses the
    result ([lang_expr](https://sqlite.org/lang_expr.html#cosub), ADR 0034 probe P10).
  - A correlated subquery has one answer for each distinct value of `outer` (the record, rule
    13c).
  - A scalar subquery reads a row of the first tie group of the answer, or NULL when the answer
    is empty. `IN` reads the rows as a bag, and `EXISTS` reads only whether a row exists.
  - A subquery is correlated when one of its column references, also in a nested subquery,
    reads a cell of an outer row. `Query.outer` (`SubqueryShapes.outer`) is not this test: it
    counts the cells of the queries around the subquery, also when the subquery reads none.
- **The certificate of expression subqueries (P7)** is a finite table, not the context: one entry
  for each uncorrelated subquery, and for each correlated subquery and value of `outer` that it
  gives a choice for. An entry holds a certificate of the inner query and, for a scalar subquery,
  an optional chosen row. `Valid` holds when each entry's certificate is valid and the chosen row
  is absent exactly when the inner result of that certificate is empty, and otherwise is a member
  of its first tie group: the row, not a position, is the choice, because the tie group is a bag.
  `Valid` is decidable by recursion over the finite nesting. A missing entry stands for the
  default certificate with the first row, so the default table is empty and valid. The evaluator
  builds `EvalContext.subqueries` from the table with the chosen row first, so the present
  reading (`rows.head?`) reads it. Completeness needs one entry for each pair of `index` and
  `outer` that a run reads, and a run reads finitely many.
- **Known limit.** Two calls of a correlated subquery with the same outer values read the same
  rows. Two uses of one CTE are different subqueries, because resolution copies a CTE for each
  use (`M/Queries/Select/CommonTableCopies.lean`), so they choose independently: more than ADR
  0034 probe P9 shows, where SQLite materializes the CTE once.

The flags `firstCertain`, `rowsCertain`, `sourceCertain`, `Query.windowCertain`, `certainCut`,
`Query.distinctCertain` and `CompoundOperator.keepsCertain` stop giving the fault `.may` on the
query path. Each becomes the certainty test of its step (D4), which selects the output form (D9).
`EvalContext.Quiet` (`M/Queries/Evaluation/ExprFault.lean`) and `EvalContext.QuietAt`
(`M/Queries/Evaluation/QueryPlainLaws.lean`) lose their two certainty conjuncts together.
"Certain" in a proof is the proposition `ND.Certain`.

**Writes keep their refusals.** These write paths read the flags today: `INSERT … SELECT`
(`Resolved.Query.productions`, `Query.productionOver` in `M/Schema/Rows/InsertSelectSource.lean`,
over `Query.source` and `Query.run`), and `cellsReady` (`M/Schema/Writes/StatementClock.lean`),
`updateJsonReady` and `deleteJsonReady` (`M/Schema/Writes/JsonReady.lean`), which call
`anyMayFail` over the fault of `Expr.evaluate`: `.may` for a scalar subquery when `firstCertain`
is false, and for `IN` when `rowsCertain` is false. Each slice that stops a flag from giving
`.may` on the query path keeps it as a check on these paths, so a write is accepted only where it
is accepted today. Their laws that use `EvalContext.Quiet` or `EvalContext.QuietAt` get the
certainty of the subqueries as a separate premise.

### D6. Failures

A run can fail (D1) for one certificate and not for another; its *error* is the output that the
present code gives for that run. Over the valid certificates of a query, three cases:

- **None fails.** The output comes from the results (D9), and the three theorems of D1 apply.
- **Each fails with the same error.** The output is that error, as today. Soundness holds with no
  case to check. Completeness and the sample theorem do not apply: the meaning can permit a
  result there, for example the NULL that `Aggregate.eval` gives for a `sum` that overflows.
- **Otherwise** (some fail and some do not, or the errors differ) the readiness check refuses the
  query, and its output is `Output.unmodeled`.

Today `Query.fails` reads only the groups of the sample order, so the model gives the outcome of
that order as certain. A `.may` fault of a real fallible call, for example a softened fault of a
subquery (`Query.subqueryRun`), stays unmodeled. The bag module gets no error type.

**How the readiness check decides.** It classifies each kind of failure of D1 as *never*
(no valid certificate), *always* (every valid certificate) or *sometimes*, and combines them:

- **Mismatch.** `Query.bindWindow` gives no query when `windowInteger` gives no integer for the
  value bound to `LIMIT ?` or `OFFSET ?`; for example the TEXT `'2'` gives 2 and the TEXT `'x'`
  gives none. It reads only the bound values, so it is never or always. When it occurs, SQLite
  stops before it reads a row, so the mismatch is the error of every certificate.
- **Overflow.** `Query.fails` is true for an aggregate query whose `query.limit` is not `some 0`
  when an aggregate call fails (`Aggregate.fails`: only `sum` can fail) on a group of
  `queryGroups` over the rows after `WHERE`, also on a group that `HAVING` or the window removes
  later. Each `sum` call on each group whose input bag no choice selects is classified by a
  test over that bag (the record, correction 3, gives one, reasoned and not tested; slice 2
  proves the law of the test that it uses). The arrangements of different calls and groups are
  independent choices (P4). So the overflow is *always* when one call is always, *never* when
  every call is never, and *sometimes* otherwise.
- **Faults.** A fault of the run is classified by the certainty tests of the steps whose rows the
  fallible call reads (D4); a `.must` fault (`Query.mustFail`) is always.

The query is in the first case when each kind is never. With a mismatch, it is in the second case
with that error. Without one, it is in the second case when one kind is always and each other
kind is never. Each other combination is refused.
Where a test is missing (a `sum` over an input bag that an earlier choice selects, or a fallible
call over rows that a choice selects), the check takes the kind as *sometimes*, so it can refuse
more than it must. If such a refusal makes a statement unsupported that is predicted today and
whose failure depends on no choice, the slice stops for an owner decision.

### D7. Membership check

A membership check tells whether one given ranked result `r` is permitted: `∃ r', meaning r' ∧
r'.canon = r.canon`. It has three levels. Each level is defined for every modeled query on which
no valid certificate fails (D6).

- **Level 1: check with a certificate.** `checkWith c r := Valid c && !fails c &&
  (run c).canon == r.canon`. By soundness, `checkWith c r = true` implies that `r` is permitted;
  by completeness, each permitted `r` has a `c` that passes. Required for each clause and
  function, in the slice that integrates it.
- **Level 2: automatic check.** `check r` gives `permitted`, `notPermitted` or `unknown`. It
  finds certificates and calls Level 1.
  - *Decoders.* A step whose choice a result can show has an optional decoder from `r` to a
    choice of the step, with a stated *domain*. Its law: for each permitted `r` in the domain,
    some valid certificate that contains the decoded choice gives `r`. The slice that integrates
    the step defines the decoder and its domain and proves the law, with the record (2a) as
    input. A choice is *visible* in `r` when `r` is in the domain of its decoder.
  - Only a class, group or row that `r` shows can have a visible choice. A class or group that
    the outermost window, `HAVING` or DISTINCT removes has a hidden choice, also when the
    removal does not read the choice (for example `ORDER BY` on a grouping key with `LIMIT 1`).
  - *Hidden choices* are all others. One whose certainty test (D4) holds needs nothing. The
    others are found by a bounded search over the valid choices of each step: at most `limit`
    evaluations of Level 1.
  - **Sound** (required): `check r = permitted` implies that `r` is permitted, and
    `check r = notPermitted` that it is not. **Complete** (required when each choice is visible,
    or hidden with a certainty test that holds, and also when the search covers all valid
    certificates within `limit`): `check r ≠ unknown`. Elsewhere `unknown` is permitted.
- **Level 3: compact description and closed formulas** (record 2b, 2c), and certainty recovery:
  a test that the output of a step is certain over an uncertain input, for example `count(*)`
  over an inner `LIMIT 2` of at least two rows. One optional slice with its own line budget
  (owner decision 10). That a tactic can search and leave the kernel only the certificate is not
  tested.

**Hard shapes.** The record (2d) gives four shapes that contain a known hard problem (reductions
reasoned, not tested) and a fifth with no known efficient check. There Level 2 can give
`unknown`, and the client gives a certificate to Level 1. The limit is an argument of `check`
with a default value (owner decision 9).

**Flexibility.** Level 1 is the primitive. Each automatic check is a helper over it, so no result
that a certificate can show is closed to a client. A claim over a symbolic database ("for every
database with this schema, the result is permitted"), and "not permitted" in a hard shape above
the limit, need a proof with the laws of the steps.

### D8. Code structure

- **Generic module.** A new directory `M/Certificates/`, a sibling of `M/Bags/`, with no SQL
  types, imports only `Init`, `M/Bags/` and its own files. It has the interface of a step that
  chooses (choice type, default, validity, meaning step, step with a choice, sound and complete
  laws), its optional parts (certainty test, search candidates, decoder, closed formula), the
  combinators (a chain of two steps, and one choice for each member of a bag over
  `Bag.traverse`) with their laws, and the Level 1 check and the bounded search with their laws.
- **One place for each step.** Each clause or function that chooses provides its instance of the
  interface in its own file or in a sibling file named after it.
- **Dispatch.** `Aggregate.eval` and `Aggregate.fails` (`M/Queries/Evaluation/QueryEval.lean`)
  and `Aggregate.decidingRow` (`GroupRow.lean`) are each one `match` over all aggregates. The end
  property: each arm calls one definition of the step's files and has no logic of the choice.
  The arrangement of each call is an argument of `Aggregate.eval`, because one list feeds all
  calls of a group today. The review of slice 2 checks it; no permanent reviewer rule is added.
- **Checks.** An import test like `tests/model_bag_imports_test.py` checks the imports of
  `M/Certificates/`. Each file stays below the 200-line limit of the workspace rules; a step
  whose certificate material does not fit in its file moves it to a sibling file.

### D9. Outputs for users

The design of the output form and of programs that read it is owner decision 8. The
recommendation:

- **The listed forms stay where a listing exists today.** `Output.rows` and `Output.oneOf` come
  from `Output.ofResults` of `Query.possibleResults`, without a change of their definitions, when
  the query is *listable*: the certainty test (D4) of each step that chooses holds, except the
  outermost window and tie groups. A test may be conservative, so a query whose result depends
  on no choice can be not listable (D13, kind ii). Then the inputs of the window are certain,
  and the listing law holds:
  `listable → (r ∈ possibleResults ↔ ∃ r', meaning r' ∧ r'.canon = r)`, from the theorems of D1,
  the certainty laws of D4 and `mem_windowResults`.
- **A new form for the other queries.** `Output.permitted (result : Ranked (List Value))`: one
  permitted result, the canonical form of the run with the default certificate; the meaning
  gives the others.
- **Claims on outputs** (`M/Programs/Claims/QueryOutputs.lean` and `OutputPermits.lean`).
  - `Output.returnsResult`, `Output.hasRows` and `Output.hasNoRows` are universal over the
    results of an output, so they are false on `Output.permitted`, as on `Output.unmodeled`. A
    universal claim about such a query is proved over the meaning.
  - `Output.Permits (.permitted r) list` is `r.arrange list`: the sample is a permitted result,
    so this existential reading is sound.
  - `Output.Equivalent` relates `Output.permitted` to no output, also not to itself, because two
    queries with different meanings can have the same sample. `Output.equivalent_equivalence`
    becomes symmetry, transitivity, and reflexivity on each other output.
- **Programs** (`packages/belay/Belay/Sqlite/Programs/`). `Sql.Branch`
  (`Claims/ExecutionBranches.lean`) continues with each observation that `OutputChoice` permits,
  and `Sql.check`, `check_query`, `Sql.SucceedsFrom`, `Sql.ExecutionSucceeds` and
  `OutputChoice.Checked` require the continuation on each branch. With `Output.permitted` as one
  more observation, the continuation would be checked only on the sample, so a claim that is
  false for another permitted result would become provable. Two rules are sound (owner decision
  8):
  - **(p1) Stop.** A step whose output is `Output.permitted` acts as a stopped step, as for
    `.ended`: `Sql.runFrom` and `Sql.Branch` record the output, keep the connection and return
    no value, so the five predicates above are false at it. The decision procedures stay, and
    `Sql.EquivAt` compares two such branches as two programs that stop with the same unmodeled
    reason. Cost: a claim about a later statement, also one that does not read the result, is
    no longer provable.
  - **(p2) Continue over the meaning.** `Sql.Branch` continues from a `.permitted` execution with
    the output and with `.rows r'` for each `r'` that the meaning of the statement permits
    (`OutputChoice` gets the meaning as an argument), and `Sql.ExecutionSucceeds` and
    `OutputChoice.Checked` require the continuation on each. Cost: the program layer reads the
    meaning; `Sql.decidableSucceedsFrom` and the decision of `Sql.check` hold only without a
    `.permitted` output, so they move to a Boolean check with a law, and a claim that passes such
    a step is proved by hand over the meaning.
  - In both rules `runScriptStep` does not change, so the runs of the conformance runner
    (`VerifierConformance/Tooling/Conformance/RunPass.lean`) do not change.
- **Other consequences in the code.** `Query.possibleResults`, `possibleOn` and
  `NativeOutput.fits` do not change; outputs read `possibleResults` only for a listable query.
  `Output.beq` grows from 25 to 36 cases; each other `match` over `Output`, for example
  `Output.endsRun`, `queryResult` (the sample rows) and `StatementExecution.expand` (one
  execution), gets one case.
- **Bridge laws.** `Resolved.Query.returnsResult_possible` and `Run.send_returnsResult_select`
  get the premise that the query is listable. The rules of `sql_select` are restated as laws of
  the steps of D4.

### D10. Conformance

- **No judge change.** The prediction format, the judge, `integrity/judge.lock.json` and the Lean
  runner check do not change. The runner predicts with the sample, also for `Output.permitted`.
  A permitted native result that differs from the sample more than the judge accepts gives
  `DISAGREE`, which each corpus forbids; a change needs its own judge pull request.
- **Stability.** The rows of the sample do not change in any slice. A prediction of today changes
  only when the readiness check of D6 refuses the statement, and new predictions appear only for
  newly modeled statements. If a newly modeled statement of a corpus gives `DISAGREE`, the slice
  stops for an owner decision (owner decision 11).
- **One-sided evidence.** Issue 495 stays open: conformance checks the sample, so a model that
  permits too many results passes.

### D11. Slices

One task file and one status file cover the slices. Each commit that changes what a user sees
updates `docs/semantic-subset.md` and the user documentation in the same commit.

| Slice | Content |
| --- | --- |
| 1 | The additions to the bag module (D3) and the generic module `M/Certificates/` with its import test (D8). No other change. |
| 2 | One block over each source that is not a subquery (D4): tables, the tables of the initial database (`Source.initialTable`), `json_each` (`Source.each`), pragma sources (`Source.pragma`) and a query without FROM. In it: the meaning, the certificate arguments, the theorems, the listing law, `Output.permitted` and the program rule (D9), the certainty tests, Levels 1 and 2 (D7), the order-reading values (#494 within one block, the group row of #309), the readiness check (D6), the restated bridge laws and `sql_select` rules, and the correction of `docs/semantic-subset.md`. `Query.distinctCertain` stops giving `.may`. |
| 3 | Derived sources, CTEs, views and compound terms (D5): the nested LIMIT becomes modeled; `sourceCertain` and `keepsCertain` stop giving `.may`. |
| 4 | Expression subqueries (D5): the certificate table of P7 and the contexts that the evaluator builds from it; `firstCertain`, `rowsCertain`, `windowCertain` and `certainCut` stop giving `.may` on the query path and stay as checks on the write paths of D5; `EvalContext.Quiet` and `EvalContext.QuietAt` change together. If the owner accepts decision 7, slice 4 also deletes `experiments/realizable-results/lean/` and writes into the findings the last revision that builds it. |
| 5 | Optional, if the owner decides it after slice 4: Level 3 (D7), with its own line budget. |

### D12. What each slice shows

- **Slice 1.** The modules build with no `sorry`, and the import tests of both modules pass.
  Small examples, decided by `decide +kernel`, show each new operation and each combinator, and
  show Level 1 and the bounded search on a step of the examples. The predictions and the
  verdicts do not change.
- **Slice 2.** The theorems of D1 and the listing law hold for each block over sources that are
  not subqueries; Level 2 is sound, and complete in its required cases. Kernel examples show
  `group_concat` over a tie, a grouping term over `'a'` and `'A'` under `NOCASE` and over JSON and
  text, DISTINCT under `NOCASE`, `min` over a tie, and `sum` over `MAX_INT, 1, -1` (refused), over
  `MAX_INT, 1` (the error) and with `LIMIT 0` (empty); Level 2 with a visible choice, two hidden
  choices (an aggregate that `HAVING` reads, a group that `ORDER BY` with `LIMIT 1` removes), a
  search that succeeds and one that stops at its limit; and the program rule. Authored cases,
  recorded from native SQLite, cover each newly modeled shape; the mutants of
  `conformance/possible_result_mutants.py` are still killed. The verdicts do not change, except
  for the statements of D6. The slice lists these, and each test and claim that changes under D9
  with its restatement (owner decision 13).
- **Slice 3.** The theorems hold for nested blocks. Authored cases cover the nested LIMIT of #309
  and `UNION` under a collation. A kernel example shows that Level 1, with a certificate, accepts
  SQLite's `1, 2` for the flattened LIMIT, and another shows an ORDER BY in a derived source with
  an outer `group_concat` (#494).
- **Slice 4.** The theorems hold with expression subqueries. Authored cases cover a scalar and an
  `IN` subquery over a tie, correlated and uncorrelated. Kernel examples show one answer of an
  uncorrelated subquery for all outer rows, and each row of the first tie group of a scalar
  subquery with a certificate. Each write path of D5 refuses what it refuses at the start.
- **Slice 5.** Its evidence is decided with it.

Authored cases use data on which the tested builds give the sample, because another permitted
result gives `DISAGREE` (D10); a kernel example covers the other results. Each authored case has a
test timeout. Each slice ends with `just test-full`, `just verdict` and the mutant tests that it
changes.

### D13. Line budget and capability effects

The last recorded count of the simplification goal is 102,024 code lines (ADR 0034 milestone,
change `pmvpzukutqxx`, scc 3.7.0); the goal is at most 45,000. The guesses below are net changes
from change `qwynurnwwqnq`, the parent of the experiment commit `mukonmwuumqn`. They do not
include the experiment's Lean part (253 code lines, owner decision 7), which slice 4 deletes.
They are guesses, not measurements.

| Slice | Guess (code lines, net) |
| --- | --- |
| 1 | +550 to +850 (bag module +300 to +450, `M/Certificates/` +250 to +400) |
| 2 | +700 to +1,300 |
| 3 | +250 to +450 |
| 4 | +250 to +450 |
| Total of slices 1 to 4 | +1,750 to +3,050 |
| 5 (optional) | not estimated; decided with the slice |

The experiment needed 242 code lines over its own small evaluator; the model has more clauses
and the bridge laws of the surface. ADR 0034 measured 1,952 lines against an estimate of 770 to
1,020, so these guesses can also be low, and they do not include the difference between the
program rules of owner decision 8. Each slice records measured counts with the counter of the
goal. If a slice ends above its part, the work stops for an owner decision (owner decision 6).

**Capability groups of the simplification goal.** The goal's scoring rule: "A group receives
one point only when its complete baseline capability remains. A partial loss, narrower supported
domain, stronger proof assumption, weaker conclusion or missing execution quantifier receives
zero. Renaming and generic proof derivation receive full credit when the original claims remain
derivable." New features do not offset losses. Each loss needs an explicit owner decision and the
corresponding specification amendment before implementation. Success needs 27 of the 30 groups,
with every essential group (S01 to S04, S06).

The effects against today's model, by kind:

- **Gains.** Statements that are unmodeled today only because of a flag become modeled (D5).
- **(i) Claims that are false for SQLite.** Today the model gives one result as certain where
  SQLite permits more: order-reading aggregates (#494), `min` and `max` over equal values that
  differ, the row of a group, and the outcome of a `sum` whose overflow depends on the order. The
  first three get `Output.permitted` and a restatement over the meaning; the last becomes
  unsupported (D6).
- **(ii) Losses from conservative tests.** A statement whose result depends on no choice gets
  `Output.permitted` or becomes unsupported because a certainty test (D4) or the readiness check
  (D6) is conservative. Example: `total` over `MAX_INT, 1, -1` gives 2^63 in each order
  (`search7.py`), but a test that treats an order that overflows as a choice fails. Slice 2
  lists each such statement of the tests and corpora.
- **(iii) Stronger premises.** The bridge laws get the premise that the query is listable (D9).
  With (p2), the decision procedures of programs get the premise that no step has the output
  `Output.permitted`; (p1) instead removes claims about the statements after such a step.

| Group | Gains | (i) | (ii) | (iii) or (p1) |
| --- | --- | --- | --- | --- |
| M07 (aggregation, grouping, DISTINCT, compounds, ordering, windows) | DISTINCT and compounds over equal rows that differ | order-reading aggregates, `min`/`max`, group row, `sum` overflow | possible | none |
| M08 (subqueries, derived sources, CTEs, views) | nested LIMIT, ties in subqueries | order-reading values over a derived source (#494) | possible | none |
| M10 (JSON) | none | JSON group aggregates | possible | none |
| S04 (claims over every database, essential) | none | one-value claims | through M07, M08, M10 | listable premise |
| S03 (programs), S06 (complete-execution equivalence), essential | none | none | none | (p2) premise, or (p1) narrower domain |

Under the rule as written, each group with an entry in (i), (ii) or (iii) scores zero: M07, M08,
M10, S04, S03 and S06, so 24 of 30 groups and three essential groups lost, and the goal fails. A
restatement over the meaning does not make the claims of (i) "remain derivable": they are false
for SQLite. ADR 0034 decision 4 is a related precedent: the owner counted S04 and S06 as retained
when claims that a result without ORDER BY is one sorted list were restated on bags, for ADR 0034
only. Owner decision 13 asks which kinds an amendment covers. Slice 1 changes no capability;
slice 2 does not start before decision 13 and its amendment.

## Consequences

- **More statements are modeled** (D5, D13 gains), and a statement whose failure depends on a
  choice becomes unsupported (D6).
- **One answer stays.** The runner predicts the sample (D10).
- **Claims become weaker where SQLite is free** (D9), and the capability accounting needs owner
  decision 13.

## Alternatives considered

**Keep the bags at the end and add more checks.** Each order-reading value would get a certainty
check, as `distinctCertain` today. This makes the queries of #494 unmodeled instead of correct,
each new shape needs a new check, and no theorem says that the checks are complete.

**A computed listing of all permitted results.** The version of 2026-11-29. A listing can have
`n!` members and needed a runner limit and a second judge rule. The owner's purpose is to reason
about the set (Overview).

**One evaluator over a choice monad.** Each reorder would be a permutation, so the meaning would
go over `n!` arrangements where one bag suffices, and users prove with the laws of bags.

**A meaning or a sample that follows SQLite's plans.** Both need a model of the planner (indexes,
the flattener, the deletion of an ORDER BY in a subquery), which each SQLite release can change
(#496). A new sample also changes predictions of statements that are modeled today.

**`ND`-valued expressions.** Each expression law would become a law of `ND`, and each proof that
reads an expression would change. D5 keeps the expressions deterministic over a context.

## Not decided here

- **Writes that read the order of a query** (`Resolved.Query.productions`, `Table.accessOrders`,
  `Query.totallyOrdered`). They keep their rules and refusals (D5).
- **Issue 495**: whether realizability (Part A) becomes a check of the model, and whether Level 2
  or 3 feeds conformance (D10).
- **The claim-proof tactic** of the pilot record of #488, and a tactic that searches for a
  certificate (D7, Level 3).
- **ORDER BY and FILTER inside aggregates, window functions and bare columns.** The restrictions
  stay.
- **Narrowing a slack source.** Each one needs native evidence and its own decision (D2).
- **Shared choices.** Whether two uses of one CTE share one choice (D5, known limit).
- **The right member of `INTERSECT`** (D4). If native evidence shows that SQLite can give it, the
  meaning, the certificate, the evaluator and the certainty test of `INTERSECT` change together.

## Owner decisions

**Decided by the owner on 2026-11-30.**

- A listing of all permitted results is not required (D1, D3).
- The certificate evaluator with its sound and complete theorems (D1), and the membership check
  in three levels (D7).
- The judge slice is removed: no change of the prediction format, the judge or the lock (D10).
- The code-structure rule (D8).

**Open.** The numbers continue the list of 2026-11-29.

1. **The meaning.** The wide meaning of the documentation (D2, recommended), or a realizable
   meaning that follows SQLite's plans.
2. **The sample.** The present evaluator (D1, recommended), or a sample that follows SQLite's
   transformations, such as the flattener.
3. **The judge.** Superseded: the judge slice is removed (2026-11-30).
4. **Large outputs.** Superseded with the listing; decision 8 replaces it.
5. **`pick` and emptiness.** Primitives, or derived (recommended): `Bag.pick b` is
   `fun a => a ∈ b` and emptiness is `b.card = 0`. Slice 2 adds a primitive only if a proof needs
   it.
6. **Line budget.** Accept the guesses of D13, +1,750 to +3,050 code lines for slices 1 to 4,
   with a stop for an owner decision when a slice ends above its part (recommended), or fix a
   lower budget and narrow the slices.
7. **The experiment.** `experiments/realizable-results` comes to the main line with this ADR as
   its evidence (recommended), or it stays out. Its Lean part (253 code lines with
   `Axioms.lean`) counts in the goal until slice 4 deletes it (D11).
8. **The output of a query that is not listable, and programs that read it** (D9).
   - The form: (a) `Output.permitted` with the sample, the listed forms staying where a listing
     exists today (recommended, the least code); (b) a form with a list of known permitted
     results, which still needs the program rule because the list is not complete; or (c)
     `Output.unmodeled`, with no program rule, but the statements of #494 that are modeled today
     become unmodeled.
   - The program rule for (a) and (b), as D9 describes them: (p1) stop, or (p2) continue over
     the meaning. Recommended: (p2), because it keeps the claims that do not read the result;
     its costs are in D9 and D13 (kind iii).
9. **The default search limit of Level 2** (D7). Recommended: 1,000 evaluations of Level 1, as
   the default value of an argument of `check`. Slice 2 measures the kernel time of a search at
   the default, and the owner can change it then.
10. **Level 3** (D7). Decide after slice 4, from the measured counts and the cases that Level 2
    leaves `unknown` (recommended), or plan it now as slice 5 with a budget.
11. **A newly modeled statement of a corpus that gives `DISAGREE`** (D10). The owner chooses for
    its shape (recommended): it stays refused until a judge change, or a judge pull request comes
    first. Or: the runner gives no prediction where a present flag would refuse, so newly modeled
    statements get no conformance evidence.
12. **The required cases of Level 2 completeness** (D7). Each choice visible or hidden with a
    certainty test that holds (recommended), or a wider set, for example the row of a group.
13. **Capability accounting and the scoring rule** (D13). Under the rule as written the goal
    fails. The options, each with what it covers:
    - (a) Amend the rule for kind (i) only. Proposed text: "A claim that one result is certain
      where SQLite permits more than one is not part of a baseline capability. Its restatement
      over the permitted results, or the refusal of a statement whose outcome SQLite does not
      fix, is no loss." Kinds (ii) and (iii) stay losses, so S04, S03 and S06 still score zero.
    - (b) Amend for kinds (i) and (ii): add "A statement whose result does not depend on a
      choice and that a conservative certainty test or readiness check gives as
      `Output.permitted` or unsupported is no loss, when slice 2 lists it." Kind (iii) stays a
      loss, so S04, S03 and S06 still score zero.
    - (c) Amend for kinds (i), (ii) and (iii) (recommended, with (p2) of decision 8): add "A
      premise that a query is listable, or that no step of a program has the output
      `Output.permitted`, is no loss when each claim that loses it has a restatement over the
      meaning." With (p1), the claims that (p1) removes are in none of the kinds, so S03 and S06
      still score zero. The amendment says what is no loss; whether each group scores is
      checked when slice 2 lists the affected claims.
    - (d) Approve the losses under the present rule. The goal then fails unless the owner also
      changes the success threshold or the essential groups.
    - (e) Reject the losses. Slices 2 to 4 then do not start, and this ADR needs a meaning that
      keeps the present single results, not the wide meaning that decision 1 recommends.
