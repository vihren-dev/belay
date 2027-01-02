# ADR 0035: Query meaning composed over bags

Date: 2026-11-29. Status: ACCEPTED by the owner on 2026-11-30. The owner accepted the second
amendment of D9, of 2026-12-04, on 2026-12-08. The amendment of D1, D7, D8, D9 and D12 of 2026-12-04
for issue 524 (direct block laws and the sample in `Output.Permits`) was accepted by the owner
on 2026-12-05. The owner decided the condition of D6 for slice 3 and
decision 11 for one shape on 2026-12-06 (Owner decisions).
The owner accepted two amendments on 2026-12-08 as a record of the code: the amendment of
D11 of 2026-12-07 for the stages of slice 4, and the amendment of 2026-12-08 in D3, D5, D6,
D9, D10, D11, D12 and D13, which records what slices 3 and 4 admit, list and refuse.
Owner decisions has the further decisions of that day.
Audience: designers and reviewers.
Changed 2026-11-30 after the owner's decisions of that day (Owner decisions), the reviews of
the commits and one external review: the ADR decides contracts and leaves the analysed rule of
each step to the record, and a function that finds a certificate carries no law (D7).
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

## Amendment for nondeterministic execution

Proposed on 2026-12-25. [ADR 0037](adr-0037-nondeterministic-execution.md)
takes precedence on approval and merge. Retain the independent successful
query meaning and structured membership witnesses.

- D1–D6. Actual version-specific behavior governs documented guarantees.
  A producer makes choices before a window selects rows. Prove the relation
  to the pure meaning under explicit demand, stability and fault assumptions.
  Keep mixed success and failure branches in execution, outside the bag.
- D7–D8. Compose witnesses through the stateful consumer. Check one
  directly checkable witness without enumerating alternatives. Query owns
  production and the shared core owns generic nondeterminism.
- D9–D10. Generalize program rule (p2) to every concrete reply with its own
  successor. Remove raw descriptor branches. A sample can drive a run.
  Use membership for conformance and a separate test for uniqueness.
  A failed search alone cannot reject an observation.

D11–D13 retain the historical delivery and capability record. ADR 0037 D15
governs the new migration.

## Overview

ADR 0034 made the output of a query a ranked bag or a choice between ranked bags. Inside a query,
the model still computes one list of rows, and the bags start at the last step of the outermost
query. Where a step inside the query reads an order that SQLite does not promise, the model has a
certainty check, or it has no check and gives one result as certain.

This ADR gives each query a meaning that is composed from one step for each clause, over the bag
module. Next to the meaning, the present list evaluator gets a *certificate*: the choices of the
steps that choose. With a certificate, evaluation stays deterministic. The *sample* is the
evaluation with the default certificate, and its rows are the rows of today. Two theorems connect
the evaluator and the meaning. A membership check, built on the certificate, shows that one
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

**Bags at the end.** `Query.possibleResults` (`M/Query/Eval/PossibleSources.lean`) is
`(windowResults offset limit (tieGroupRows …)).map canon`: the tie groups of the records of the
outermost query, and each choice of a window that cuts a group. `Output.ofResults` makes
`Output.rows` of one result and `Output.oneOf` of two or more.

**Certainty flags.** Each consumer that reads an order of an inner list has a Boolean check:

| Check | Where | Consumer |
| --- | --- | --- |
| `certainCut`, `Query.windowCertain` | `M/Query/Eval/PossibleSources.lean` | the window of a subquery |
| `SubqueryRun.firstCertain` | `M/Expressions/Operations.lean` | a scalar subquery |
| `SubqueryRun.rowsCertain` | same | `IN` with a subquery |
| `SubqueryRun.sourceCertain` | same | a derived source (`QuerySource.join`) |
| `Query.distinctCertain` | `M/Query/Eval/QueryOutputs.lean` | `SELECT DISTINCT` |
| `CompoundOperator.keepsCertain` | `M/Query/Eval/CompoundExecution.lean` | `UNION`, `INTERSECT`, `EXCEPT` |

A false check gives the fault `.may` (`ExprEval.lean`, `QueryOutputs.lean`); the statement is then
not ready (`M/Execution/Dispatch/StepSemantics.lean`) and its output is `Output.unmodeled`. For a
derived source, `QuerySource.join` (`M/Query/Eval/QueryOperations.lean`) gives no source rows
instead. The query then has no run. The readiness check of the statement does not read a missing
run (its `ran.all` holds), and when the statement is ready, `Output.ofStep` gives
`Output.unmodeled` because the query has no result. Examples: the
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
  (`M/Query/Eval/QueryEvaluation.lean`) makes it a double (a REAL, a BLOB, or a TEXT that does
  not convert to an integer). Whether `sum` fails can depend on the order (D6). The record
  (correction 2) shows cases.
- `min` and `max` over values that compare equal but differ give one of them; with an index,
  SQLite 3.51.0 gave another tied member of `max(x)` than without one (local probe `p3.sql`).
- The row of a group (`Query.groupRow`, `Aggregate.decidingRow`, `Query.firstRowColumns`) is the
  first row in source order, or the row of the deciding `min` or `max` (ADR 0030, D5), the
  interim rule of #309. `resolveQueryBodyTraced` (`M/Resolution/Select/QueryBody.lean`)
  refuses bare columns (`.bareColumn`), so the row changes a result only through the grouping
  terms, for example over `'a'` and `'A'` under `NOCASE`.

**Prediction and judge.** The conformance runner predicts the one list of `Query.run`
(`statementOutput`, `M/Execution/Dispatch/OutputSemantics.lean`). The judge (`judge/outputs.py`)
compares it with the native rows as a bag, or by the recorded tie groups; the possible results
reach only the Lean runner (`NativeOutput.fits`). For a record whose native version has
outputs (`WITH_OUTPUTS`), a `null` output gives `MODEL_UNSUPPORTED` when the predicted initial
state agrees with the recorded one, and `DISAGREE` otherwise (`predicted_verdict` in
`judge/compare.py`). Each of the 59 corpora in `judge/claims.json` forbids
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
marked as reasoned. It is non-binding input. This ADR decides the contracts (D4, D6, D7). The
record's certainty tests are input for the tests of D4, which the slice of a step defines and
proves. Its decoders and formulas are input for finders, which have no law (D7).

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
  mismatch, as `QueryRun` has them today (`M/Query/Eval/QueryOutputs.lean`). A decidable
  predicate `Valid c` says that each choice in `c` is one that its step permits. Whether a choice
  is valid depends on the input that its step gets in that run, for example that an arrangement
  is a permutation of the group that the earlier steps gave. So `Valid` is a predicate of the
  query, the database, the context and `c`, and the evaluator decides it along the run.
- **What a certificate holds.** Each choice that a step of the query makes over a list that
  SQLite does not order: an arrangement before a window (P1), the kept member of a class (P2,
  P3), an arrangement of the rows of an aggregate call (P4), the member of an extremum class
  (P5), the row of a group for each reader (P6), and the certificates of the subqueries with
  the row that a scalar subquery reads (P7, D5). The order inside a tie group of the outermost
  result (P8) is not part of a certificate: a ranked result keeps each tie group as a bag.
- **The sample.** The evaluator with the default certificate `default`. The default choice of a
  step is a function of the input of the step (the list as it is, its first row, the row of
  `Aggregate.decidingRow`), and it is valid for each input. The rows of the sample are the rows
  of `Query.results` today: scan order, stable sort, first rows. The present
  list functions get the certificate as an argument, and the sample is their call with
  `default`, so no second evaluator exists. The conformance runner predicts with the sample
  (D10). `Query.run` keeps these rows.

The evaluator gives an optional run. It gives no run when `Query.source` gives `none`, as
`QuerySource.join` does for a derived source whose run fails or does not end with `.done`. A
source with zero rows gives a run. A certificate *fails* when it has no run, or when one of
these holds for its run: its fault is not `.none`, its overflow is true, its mismatch is true,
or the fault of its source rows is not `.none`. For a certificate that does not fail, `run c` is
the ranked result of its run; each theorem and the Level 1 check (D7) read `run c` only there.
The theorems:

- **Sound**, for every modeled query: `∀ c, Valid c → ¬ fails c → meaning (run c)`.
- **Complete**, for every modeled query on which no valid certificate fails (D6, first case):
  `∀ r, meaning r → ∃ c, Valid c ∧ ¬ fails c ∧ (run c).canon = r.canon`.
- **Sample**, for the same queries: `∃ r, meaning r ∧ r.arrange (Query.results …)`. It is a
  corollary of soundness, of `Valid default`, and of the law that the sample list is an
  arrangement of `run default`.

**How the theorems are proved.** Amended on 2026-12-04 for issue 524; the owner accepted
the amendment on 2026-12-05. The meaning and the evaluator are two definitions, and the theorems are
not proved for each shape of a query. The meaning of a block is one relation over the bag of its
source rows, `Query.blockMeaning` (`M/Query/Steps/BlockRelationLaws.lean`): WHERE, the records of
the rows or of the groups, DISTINCT, the rank and the window, in this sequence. The evaluator
reads a `BlockCertificate`, which holds the choice of each reader of a block. One pair of laws
for each level relates the two definitions directly: an aggregate call (`callMeaning_iff`), a group
(`Query.groupMeaning_of_valid`, `Query.exists_groupCertificate`), the records
(`Query.recordsMeaning_of_valid`, `Query.exists_recordCertificate`) and the block
(`Query.blockMeaning_of_valid`, `Query.exists_certificate_of_blockMeaning`). The first law of a
pair says that the relation permits the output of each valid certificate. The second law says
that each permitted output is the output of some valid certificate. The lemma
`ND.mapM_iff_choices` gives the argument for a list of independent readers with distinct keys
one time, with no SQL type. `Query.sound` and `Query.complete` cover a query that is not
compound and has no derived source (slice 2, D11). They apply the pair of the block to the
source rows of the query, with the facts that the lookup of the source rows succeeds, that the
window binds, and that the certificate does not fail.

The first form of this decision gave each step that chooses one law of the form
`stepMeaning (form l) out ↔ ∃ choice, valid l choice ∧ out = shown (stepWith l choice)` and
composed the steps with generic combinators in `M/Certificates/`. Slices 1 and 2 implemented
that form. Issue 524 replaced it, because the direct laws need fewer lines, and the meaning of a
query, its samples and each prediction of the model stay the same.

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
- **Values that read an order take each permitted order.** An aggregate call whose list function
  can give different values on different arrangements of its group takes each arrangement, each
  call independently (D4). A *call* is an aggregate that the evaluator evaluates: a result column
  that is an aggregate, or one entry of `Query.aggregates`. `resolveQueryBodyTraced` gives the
  equal calls inside the expressions, `HAVING` and `ORDER BY` of a block one entry
  (`Syntax.Expr.distinctList`), so they read one value. A result column that is an aggregate and
  an equal call inside an expression are two calls. Reasoned from `analyzeAggregate` of 3.51.0,
  not tested: SQLite computes equal calls of a block once, so the independent choice of these two
  is slack (D2, last paragraph). `min` and `max` give each value among the values that compare
  equal to the result. DISTINCT and `UNION` keep each permitted row of a set of equal rows
  (`Bag.distinct`). `INTERSECT` and `EXCEPT` keep a row of the left operand (D4).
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
  - `Bag.groupBy`, of a relation `same : α → α → Bool` and a proof that `same` is an
    equivalence, from `Bag α` to `Bag (Bag α)`: the non-empty groups of a bag, the bag form of
    `groups` (`M/Query/Eval/QueryEvaluation.lean`). The definition needs the proof (corrected
    in slice 1): a function on bags gives one value for each arrangement of the rows, and without
    the proof the groups can depend on the arrangement. A group has no key: a reader of the grouping
    values reads them on a row of the group (P6). The comparison of the grouping terms under their
    collations is an equivalence.
  - `Bag.pick : Bag α → ND α` (one member) and emptiness, if a proof needs them as names (owner
    decision 5).
  - `Bag.filterMap : (α → Option β) → Bag α → Bag β` (planned for slice 2), for a step that keeps a
    part of its input and changes the kept members.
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

Amendment of 2026-12-08, which the owner accepted as a record: slices 3 and 4 add two listings
(D9, D11). Both are in `M/Schema/Dispatch/`, and the bag module still gets no enumeration. The
listing of slice 4 (`ExpressionRoot.listings`) reads `Query.possibleResults`, and thus
`windowResults`, one time for each choice of the answers of the subqueries.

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
| OFFSET, LIMIT | `drop`, `take` in `Query.results` | `Ranked.window` | an arrangement of the records of each tie group before the window (P1) |
| Result columns | inside `records` | `Ranked.map` | none |

**Records.** The steps from the result columns to ORDER BY work on records, as the evaluator
does (`records`, `M/Query/Eval/QueryOutputs.lean`): an output row with its sort values.
The class of DISTINCT compares the output rows only (`sameOutput`), and the kept member
brings its sort values. So for a block, `Bag.distinct` and `Ranked.rank` of the table are over
records, and `Ranked.map` to the output rows is the last step. A compound operator combines the
output rows of its terms (`CompoundOperator.combine`), and the compound then makes its own
records from the combined rows for its ORDER BY (`Query.compoundRecords`).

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

The model has no law about the operations of `Float`, which are opaque in Lean, so no law of the
first form can reason about an addition of doubles. For `sum` over integer-class inputs that are
each in the signed 64-bit range an exact test exists, which slice 2 proves in Lean; the model shows
that range where it uses the test, because `Value.sumInput?` accepts each Lean integer. No order
overflows exactly when the sum of the positive inputs is at most MAX_INT and the sum of the negative
inputs is at least MIN_INT. Each order overflows exactly when the exact sum is outside the 64-bit
range. In each other case the outcome is a choice (D6). A sufficient case that slice 2 proves for
`total` and `avg`: each input is integer-class and no order leaves the 64-bit range, by the same two
sums. A group of identical inputs is another. `total` over `MAX_INT, 1, -1` is then a choice in the
model, although each order gives 2^63 (`search7.py`; `search8.py` finds no other case in lists of at
most 200 integers; D13 kind ii). A law for such a case needs a model of doubles and a limit of the
number of inputs (Not decided here).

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
  - A correlated subquery has one answer for each distinct value of the outer cells that it
    gets (the record, rule 13c). These are the cells of `Query.sourceAfter`, so the meaning also
    reads the answer through them, and two outer rows with the same cells read one answer.
    Amendment of 2026-12-08, which the owner accepted as a record: the cells of
    `Query.sourceAfter` are the full prefix of the enclosing cells, also the cells that the
    subquery does not read. So the key of slice 4 (`ExpressionBody.cells`) is finer than rule
    13c: two outer rows that differ only in a cell that the subquery does not read can get
    different answers, which SQLite does not give. The meaning permits more results than
    rule 13c, and no result of rule 13c is lost. D11 (stage 1) is the text that applies, and
    [issue 535](https://github.com/vihren-dev/belay/issues/535) records the difference.
  - A scalar subquery reads a row of the first tie group of the answer, or NULL when the answer
    is empty. `IN` reads the rows as a bag, and `EXISTS` reads only whether a row exists.
  - A subquery is correlated when one of its column references, also in a nested subquery,
    reads a cell of an outer row. `Query.outer` (`SubqueryShapes.outer`) is not this test: it
    counts the cells of the queries around the subquery, also when the subquery reads none.
- **The certificate of expression subqueries (P7)** is a finite table, not the context: one entry
  for each uncorrelated subquery, and for each correlated subquery and value of `outer` that it
  gives a choice for. The key of an entry of an uncorrelated subquery is its index only, so each
  outer row reads the one entry. The key of an entry of a correlated subquery is its index and
  the outer cells as `Query.sourceAfter` (`M/Query/Eval/PossibleSources.lean`) makes them: the
  first `Query.outer` cells of the outer row, filled with NULL. So two outer rows that give the
  same cells read one entry. An entry holds a certificate of the inner query and, only for a
  scalar subquery, an optional chosen row. `Valid` holds when the certificate of each entry is
  valid and, for each scalar entry, the chosen row is absent exactly when the inner result of
  that certificate is empty, and otherwise is a member of the first group of its canonical form
  (`Ranked.canon`; a ranked result can have an empty group before it): the row, not a position,
  is the choice, because the tie group is a bag. `Valid` is decidable by recursion over the
  finite nesting. A missing entry stands for the default certificate and, for a scalar subquery,
  the first row of its list (`rows.head?`), so the default table is empty and valid. The
  evaluator builds `EvalContext.subqueries` from the table with the chosen row first, so the
  present reading (`rows.head?`) reads it. Completeness needs at most one entry for each
  uncorrelated subquery and one for each key of a correlated subquery that a run reads, and a run
  reads finitely many.
- **Known limit.** Two calls of a correlated subquery with the same outer values read the same
  rows. Two uses of one CTE are different subqueries, because resolution copies a CTE for each
  use (`M/Resolution/Select/SourceExpansion.lean`), so they choose independently: more than ADR
  0034 probe P9 shows, where SQLite materializes the CTE once.

The flags `firstCertain`, `rowsCertain`, `Query.windowCertain`, `certainCut`,
`Query.distinctCertain` and `CompoundOperator.keepsCertain` stop giving the fault `.may` on the
query path, and `sourceCertain` stops removing the source rows of a derived source, each in its
slice and only for the queries that the meaning covers at that slice
(D11). Each becomes the certainty test of its step (D4), which selects the output form (D9).
Amendment of 2026-12-08, which the owner accepted as a record: slices 3 and 4 do this only for
the shapes that the amendment of 2026-12-08 in D11 lists. On each other query where a test of
`CompoundOperator.keepsCertain`, `Query.windowCertain`, `firstCertain` or `rowsCertain` fails,
the output stays unmodeled, as before this ADR
([issue 538](https://github.com/vihren-dev/belay/issues/538)).
The test of DISTINCT compares the records of a class, where `Query.distinctCertain` compared only
their output rows: the step works on records, and the kept member brings its sort values to the
ORDER BY step (D4, Records). Slice 2 replaces `Query.distinctCertain` by this test,
`Query.distinctRecordsCertain`, in the evaluator and in each law that names it.
`EvalContext.Quiet` (`M/Expressions/Operations.lean`) and `EvalContext.QuietAt`
(`M/Expressions/StructureLaws.lean`) lose their two certainty conjuncts together.
"Certain" in a proof is the proposition `ND.Certain`.

**Writes keep their refusals.** For `INSERT … SELECT`, the reference model uses
`Resolved.Query.productions` in `M/Query/Eval/Production.lean`. The shared domain
defines `Query.productionOver` in `BelaySqliteDomain/Write/Source.lean`.
The checks `cellsReady` in `BelaySqliteDomain/Write/LiteralDomain.lean` and
`updateJsonReady` and `deleteJsonReady` in `BelaySqliteDomain/Write/RowMutation.lean`
call `anyMayFail` over the fault of `Expr.evaluate`. The fault is `.may` for
a scalar subquery when `firstCertain` is false and for `IN` when `rowsCertain` is false.
Each slice that stops a flag from refusing on the query path keeps it as a check on
these paths, so a write is accepted only where it is accepted today.
Their laws that use `EvalContext.Quiet` or `EvalContext.QuietAt` get the
certainty of the subqueries as a separate premise.

### D6. Failures

A run can fail (D1) for one certificate and not for another; its *error* is the output that the
present code gives for that run. A certificate with no run (D1) has no error: the present code
gives `Output.unmodeled` there, also when SQLite reports an error, for example for `SELECT * FROM
(SELECT sum(x) FROM t)` when the `sum` overflows. Over the valid certificates of a query, three
cases:

- **None fails.** The output comes from the results (D9), and the three theorems of D1 apply.
- **Each fails with the same error.** The output is that error, as today. Soundness holds with no
  case to check. Completeness and the sample theorem do not apply: the meaning can permit a
  result there, for example the NULL that `Aggregate.eval` gives for a `sum` that overflows.
- **Otherwise** (some fail and some do not, or the errors differ) the readiness check refuses the
  query, and its output is `Output.unmodeled`.

Today `Query.fails` reads only the groups of the sample order, so the model gives the outcome of
that order as certain. A `.may` fault of a real fallible call, for example a softened fault of a
subquery (`Query.subqueryRun`), stays unmodeled. The bag module gets no error type.

**The readiness check.** A decidable function gives one of three answers for a query, a
database and a context: *none fails*, *each fails with the error `e`*, or *refused*. Its law:
when it answers that none fails, no valid certificate fails; when it gives `e`, each valid
certificate fails, and `e` is the error of each. It may refuse a query of the first two cases.
The check is one definition. It also gets the optional initial database that `runStatement` gives to
`query.runOn` for the rows of `before.t`; `Resolved.Query.described` uses the default of `runOn`, no
initial database. It replaces the formula that `runStatement`
(`M/Execution/Dispatch/StepSemantics.lean`) and `Resolved.Query.described`
(`M/Schema/Dispatch/QueryOutputFacts.lean`) each write today, and `Connection.SelectReady`
(`M/Schema/Dispatch/SelectExecutionRule.lean`) gets a field for its answer. This ADR fixes no
algorithm: the slice that integrates a step extends the check and proves the law. The present code
decides each failure from the sample order only, so the check must treat these cases as dependent on
a choice until a law shows the opposite:

Amendment of 2026-12-08 for the code of slices 3 and 4, which the owner accepted as a record.
The check is three definitions, one for each kind of root, and not one:

| Root | Check | Law |
| --- | --- | --- |
| One block (slice 2) | `Resolved.Query.readiness` (`M/Query/Calm/QueryReadiness.lean`) | `Query.readinessOn_noneFails`, `Query.readinessOn_fails` |
| A root with a derived source, CTE, view or compound term (slice 3) | `LinkedRoot.readiness` (`M/Query/Calm/NestedReadiness.lean`) | `LinkedRoot.readiness_run`, over the certificates of the linked tree |
| A root with an expression subquery (slice 4) | `ExpressionRoot.readiness` (`M/Query/Calm/NestedReadiness.lean`) | `ExpressionRoot.readiness_run`, over the certificate tables of P7 |

`Query.nestedAnswer` (`M/Query/Eval/NestedDispatch.lean`) selects the check in two
steps. First, `Query.readerRoot?` gives an expression root when the expression link with its
checks succeeds (`Query.linkReaders?`) and the link has a subquery body or the context has
an aggregate of an enclosing query; a statement without subqueries in a context without
such an aggregate never gets one. `ExpressionRoot.answer` then uses the expression check.
Second, when `Query.readerRoot?` gives none, `Query.structuralAnswer` uses the linked check
through `Query.linkedAnswer`. When `Query.nestedAnswer` gives no answer, the block evaluator
and the block check give the output. This is the case for a statement of one block, for a
root with expression subqueries that keeps the answer of the block evaluator (D11, stage
1), and for a statement that the linked answer declines and the structural refusal rule
does not refuse ([issue 534](https://github.com/vihren-dev/belay/issues/534)).
`Resolved.Query.described` is now in `M/Query/Eval/NestedDispatch.lean`. It has an
optional initial database with the default of none, and `runStatement`
(`M/Execution/Dispatch/StepSemantics.lean`) gives its initial database to it. So one function
gives the readiness flag that `runStatement` stores for the query, on both paths. The flag
is not the output: when dispatch gives no answer, the flag is the value of
`Query.readyWith`, which can be true for a query that has no run, and the output of such a
query is unmodeled.
`Connection.SelectReady` has the field `readiness` for the
block check only: its field `dispatch` requires that `Query.nestedAnswer` gives no answer.
The laws of the two other roots are stated over their own checks.

Dispatch also refuses a statement by two rules that are not a readiness check: the structural
refusal rule and the total-read test (D11, amendment of 2026-12-08). The list of the cases
that depend on a choice follows:

- **Rows that a choice selects.** A failing call over rows that an earlier choice selects, for
  example a `sum` over a group of a derived source with a window. `Query.mayFail` reads
  `Query.keptExpressions` only over the rows that pass `WHERE` in one context, and for an
  aggregate query also over one empty row; the answer of a subquery can change the rows that
  pass. `Query.mustFail` also reads one context.
- **Terms that run only for some choices.** For a compound without `ORDER BY`, `Compound.ending`
  (`M/Query/Eval/CompoundExecution.lean`) does not run a term of a `UNION ALL` chain when the
  `LIMIT` is full, and does not run the right term of `EXCEPT` and `INTERSECT` when the left rows
  are empty. With `ORDER BY`, it gives a mismatch for a window value that is not an integer, no
  failure for `LIMIT 0` or when no term fails, and `.may` in each other case. Reasoned from that
  code, not run natively: `SELECT x FROM (SELECT x FROM t LIMIT 1) WHERE x > 0 UNION ALL SELECT
  sum(y) FROM v LIMIT 1` over `t` = 1, -1 and `v` = MAX_INT, 1 gives the row 1 when the inner
  window keeps 1, and the overflow error when it keeps -1.
- **An overflow that some arrangements reach.** `sum` over `MAX_INT, 1, -1`.
- **A derived source that fails.** Slice 3 gives the error of the source to the run of the outer
  query only where the outer query reaches the source: `SELECT * FROM (SELECT sum(x) FROM t) LIMIT
  ?` reports the overflow with the limit 1 and gives no rows with the limit 0 (reasoned). The
  slice states the condition as a law of the run and covers both sides with authored cases. Until
  then, and for each other shape, a valid certificate for which `Query.source` gives `none` has no
  run and no error (D1), and the present readiness check does not read it. The new check refuses
  each query that has such a certificate, and its output is `Output.unmodeled`. This can replace a
  result that is modeled today: a derived `sum(x)` over `MAX_INT, -1, 1` gives a result in the scan
  order, and overflows in the valid order `MAX_INT, 1, -1` (D13, kind i).
- **A failure under `LIMIT 0`.** `Query.fails` is false there, but `Query.mayFail` still
  evaluates the kept expressions, and `Query.subqueryRun` makes the overflow of a subquery a
  `.may` fault. So a result column with a scalar subquery whose `sum` overflows only in some
  arrangements fails for some certificates, also under `LIMIT 0` (reasoned from the code).
- **Which error SQLite reports** when two failures are possible, for example a failure of an
  operand of a compound and a window value that is not an integer.

Two facts of the present code stay. `Query.fails` is false under `LIMIT 0`, because SQLite then
skips the aggregates. Whether a window value is an integer depends on no choice: it reads only
the values bound to `LIMIT ?` and `OFFSET ?` (`Query.bindWindow`, `windowInteger`). Whether a
compound then reports the mismatch or the failure of an operand can depend on a choice
(`Query.compoundRun` takes it from `Compound.ending`), which is the last case of the list.

If a refusal makes a statement unsupported that is predicted today and whose failure depends on
no choice, the slice stops for an owner decision.

**The condition of slice 3 (owner decision of 2026-12-06).** SQLite 3.51.0, table `v(g, x)`
with the rows `(0, 7)`, `(1, MAX_INT)`, `(1, 1)`:

| Query | SQLite |
| --- | --- |
| `SELECT * FROM (SELECT sum(x) FROM v) LIMIT 1` | overflow error |
| `SELECT * FROM (SELECT sum(x) FROM v) LIMIT 0` | no rows |
| `SELECT * FROM (SELECT sum(x) FROM v GROUP BY g) LIMIT 1` | `7` |
| `SELECT * FROM (SELECT sum(x) FROM v GROUP BY g) LIMIT 2` | `7`, then the overflow error |
| `SELECT * FROM (SELECT sum(x) AS s FROM v) WHERE 0` | no rows |

So an outer query can stop before the source reaches its failure, and the error of a reached
source is not always the result of the outer query. The run of slice 3 uses two rules for a
block with a derived source:

- A bound `LIMIT 0` of the block skips its derived sources: the run gives no rows and no error.
- The error of a derived source is the error of the block only when the source fails before
  its first row and the block must ask for that row: the source is an aggregate query without
  `GROUP BY` and without a compound, and the block projects only columns of this one source,
  with no `WHERE`, `HAVING`, `ORDER BY`, `DISTINCT`, aggregate or compound.

When `Query.bindWindow` fails for such a block, the run reports the datatype mismatch before
it reads the source: `SELECT * FROM (SELECT sum(x) FROM v) LIMIT ?` with NULL bound to the
parameter gives the mismatch in the run, and SQLite gives it for `LIMIT NULL`. For each other
failure of a derived source the run gives the uncertain ending, and the readiness check
refuses the query. A compound keeps the ending rules of `Compound.ending` for its terms: for
the same rows, endings and operator choices of the operands, it gives the ending that it gave
before slice 3. The endings of an operand can differ between valid certificates, for example
a `sum` over `MAX_INT, 1, -1`. The readiness check reads the ending of the whole compound: it
refuses when the valid certificates disagree on whether the compound fails or on its error,
and also when the ending is uncertain, for one certificate or for all.
[Issue 528](https://github.com/vihren-dev/belay/issues/528) records the queries that stay
unmodeled under these rules.

### D7. Membership check

A ranked result `r` is *permitted* when `∃ r', meaning r' ∧ r'.canon = r.canon`.

- **Level 1: check with a certificate.** `checkWith c r := Valid c && !fails c && (run c).canon
  == r.canon`, with the law `checkWith c r = true → r is permitted`, from soundness. It is the
  primitive, and it is defined for every modeled query. The kernel evaluates it on concrete data
  (`decide +kernel`) where the run uses no operation of `Float`. The kernel cannot reduce these
  operations, so for a run that calculates with doubles, for example `SumState.addDouble`,
  Level 1 is a function to run, not a proof, as each such evaluation in the model today. A
  comparison of REAL values is not such an operation: `Value.compare` reads the bits as exact
  integers (`realScaled`). By completeness, on a query
  where no valid certificate fails (D6), each permitted result has a certificate that passes.
  Required for each clause and function, in the slice that integrates it.
- **Level 2: finders.** A finder is a function that proposes a certificate for a result. It has
  no law, and no theorem of the model reads it: Level 1 checks the certificate that it gives. So
  an error in a finder can lose a certificate, and cannot make a result permitted that is not.
  When a finder gives no certificate, nothing follows about `r`.
  - A step can give a *decoder*, which reads its choice from the result (the record, 2a), in a
    file next to the step (D8).
  - The finder of a block (`M/Query/Finders/BlockFinder.lean`) proposes block
    certificates lazily. `Query.proposalsOn` gives the proposals on source rows; it can
    use the decoders on the target result. This decision gives no contract for the set of the
    proposals, for their sequence or for repeated proposals: the docstrings of the module
    describe the search, and each proposal uses one evaluation of the limit.
    `Query.certificateProposals` gives the proposals of `Query.proposalsOn` when the lookup of
    the source rows of the query in the database succeeds, and only the default certificate
    when it does not. `Query.findOn` and `Query.findCertificate` search the proposals with at
    most `limit` evaluations of Level 1; the limit is an argument. `M/Certificates/` gives the
    bounded search and the lazy list of proposals, without SQL types. (Amended on 2026-12-04
    for issue 524: the first form composed the finders of the steps with generic combinators.)
  - Slice 1 gives the search, without SQL types. Slice 2 gives decoders for
    the arrangement of `group_concat`, `string_agg` and the JSON group aggregates that give
    text, because a search over the arrangements of `n` rows has `n!` cases. The record does not
    analyse `jsonb_group_array` and `jsonb_group_object`. A decoder that first reads their BLOB
    as JSON text (`readBlob`, `M/Values/Json/Jsonb.lean`) is a candidate, not analysed; without
    it the search finds their arrangement only for small groups. A later slice adds a decoder when a
    query of its tests needs one.
  - Compiled code can run a finder, and the certificate enters the proof as a term; this needs
    a term form of certificates (`ToExpr`), as the counterexample replay has for bags. A tactic
    for this is a helper (Not decided here).
- **A proof that a result is not permitted.** No certificate shows it. A client proves
  `¬ ∃ r', meaning r' ∧ r'.canon = r.canon` with the laws of the steps: a property that each
  permitted result has and `r` lacks. Where the certainty tests hold (a listable query, D9),
  `Output.rows` and `Output.oneOf` decide it as today.
- **Level 3: an optional later slice** (owner decision 10), with its own line budget: the compact
  description and the closed formulas of the record (2b, 2c), certainty recovery (a test that the
  output of a step is certain over an uncertain input, for example `count(*)` over an inner
  `LIMIT 2` of at least two rows), and checked refusals: a list of all valid choices of a step
  with its law for an exhaustive check, or a short certificate that no choice gives `r` with its
  law: a bound that `r` breaks, or, for the record's descriptions with size limits (2b), a set of
  rows of which `r` has more than the limits permit. With lower limits, a result can also break
  a description by too few rows of a set, so such a set does not exist for each refused result.
  An external review names Hoffman's circulation theorem as the source of a short certificate
  for both cases; this is not analysed. Where the
  search is expensive, it stays a finder and only the check of its certificate gets a law. The
  record's descriptions are bags of rows with size constraints; whether one such form with one
  checker (a flow) can replace the separate formulas is not analysed.

**Hard shapes.** The record (2d) gives four shapes that contain a known hard problem (reductions
reasoned, not tested) and a fifth with no known efficient check. There a finder can give no
certificate in its limit, and the client gives one to Level 1.

**Flexibility.** Level 1 is the primitive, and each finder is a helper over it, so no result
that a certificate can show is closed to a client. A claim over a symbolic database ("for every
database with this schema, the result is permitted") needs a proof with the laws of the steps.

### D8. Code structure

- **Amendment of 2026-12-04 for issue 524**, accepted by the owner on 2026-12-05. The first
  form of this decision gave `M/Certificates/` the interface of a step that chooses, the type of
  a finder for a step, and four combinators with their theorems, and each clause provided an
  instance of the interface. Slices 1 and 2 implemented it. The two items that follow replace
  it.
- **Generic module.** The directory `M/Certificates/`, a sibling of `M/Bags/`, with no SQL
  types, imports only `Init`, `M/Bags/` and its own files. It has:
  - the bounded search over a list of candidates, with its laws (`search_found`,
    `search_exhausted`, `search_stopped`);
  - the lazy list of proposals of a finder (`Proposals`), with its search;
  - the decisions that the certainty tests of D4 share: equal members of a list, single classes
    of an equivalence, and a window that cuts no tie group, each with its law.
- **One relation and one certificate for a block.** `M/Query/Eval/` has the certificate
  of a block (`BlockCertificate`, with a `GroupCertificate` for each group) and its validity as
  a decidable predicate, next to the evaluator that reads them. `M/Query/Steps/` has the
  relation of a block (`Query.blockMeaning` in `BlockRelationLaws.lean`), the pairs of laws of D1
  and the check of a block over source rows (`Query.checkOn` in `PermittedRun.lean`).
  Its laws are in `BlockListingLaws.lean`. The Level 1 check over a database is
  `LinkedRoot.check` in `NestedCheck.lean`. A group certificate
  holds the choices of the shared aggregate calls, of the result columns, of HAVING and of the
  sort terms, so two readers of one group can read different rows. The finders are in
  `M/Query/Finders/` and in the file of `M/Certificates/` whose name begins with
  `Finder`, with the root `M/Finders.lean`, so no file of laws imports a finder.
- **Dispatch.** `Aggregate.eval` and `Aggregate.fails` (`M/Query/Eval/QueryEvaluation.lean`)
  and `Aggregate.decidingRow` (`QueryOperations.lean`) are each one `match` over all aggregates. The end
  property: one definition gives the value of each arm. The evaluator keeps the definition, and
  the law of a call reads the evaluator with a choice (`call.eval context rows choice` in
  `callMeaning_iff`, `Query/Steps/AggregateChoiceLaws.lean`), so the files of the laws add no
  second logic of the choice.
  The arrangement of each call (D2) is an argument of `Aggregate.eval`, because one list feeds
  all calls of a group today. The review of slice 2 checks it; no permanent reviewer rule is
  added.
- **Checks.** An import test like `tests/model_bag_imports_test.py` checks the imports of
  `M/Certificates/` (`tests/model_certificate_imports_test.py`), and
  `tests/model_finder_imports_test.py` checks that no file of laws has an import path to a
  finder. Each file stays below the 200-line limit of the workspace rules.

### D9. Outputs for users

The design of the output form and of programs that read it is owner decision 8. The owner
accepted the recommendation on 2026-11-30, with the program rule (p2):

- **The listed forms stay where a listing exists today.** `Output.rows` and `Output.oneOf` come
  from `Output.ofResults` of `Query.possibleResults`, without a change of their definitions, when
  the query is *listable*: the certainty test (D4) of each step that chooses holds, except the
  outermost window and tie groups. A query whose bound `LIMIT` is 0 is also listable on each
  source rows: its window takes no row, so each choice gives the empty result
  (`Query.windowEmpty` in `Query.listableOn`, owner review of 2026-12-01). Over a database, a
  query is listable only when the lookup of its source rows succeeds (`Query.listable`). A
  test may be conservative, so a query whose result depends on no choice can be not listable
  (D13, kind ii). For a listable query the inputs of the window are certain or the window is
  empty, and the listing law holds for a query that is not compound and has no derived
  source. The law is about the query `bound` that `Query.bindWindow` gives with the values of
  the context, because `possibleResults` reads only a literal window:
  `listable → (r ∈ bound.possibleResults ↔ ∃ r', meaning r' ∧ r'.canon = r)`
  (`Query.mem_possibleResults_iff_meaning`), from the theorems of D1, the certainty laws of D4
  and `mem_windowResults`.
  Amendment of 2026-12-08, which the owner accepted as a record. After slices 3 and 4, a listed
  form also comes from two sources that do not read `Query.listable` of the root:
  - *A linked root with one ranking.* `Query.linkedAnswer` gives a list of one result only
    when all of these conditions hold: `Query.usesBlock` is false (when it is true,
    `Query.linkedAnswer` gives no answer and the block evaluator gives the output), the
    linked check gives a successful end, the block
    evaluator does not keep the statement (no ready block answer that passes
    `Query.orderFixed`), the admission test of the tree passes, the sample runs, and
    `LinkedRoot.onlyRanking` gives a ranking. That function tests each occurrence with the
    block tests, with one exception: a block that is not compound, has a derived source
    and has a bound `LIMIT 0` skips its derived sources (`Query.skipsDerived`) and gets the
    empty ranking before the test of its children, so a skipped child can have an uncertain
    ranking. A compound parent has no such exception: each operand needs its ranking. When all
    conditions hold, the output is `Output.rows`. When only the ranking is absent, the output
    is the permitted sample.
  - *The listing of stage 2* (slice 4, D11). `ExpressionRoot.listings` gives a list for a root
    with expression subqueries when the root has a shape that a lister covers and the work
    is in the bound of 4,096 units. It evaluates `bound.possibleResults` one time for each
    assignment of answers to the subqueries. `Query.listable` reads one block and does not
    see a choice in the answer of a subquery, so the root can be listable or not. For
    example, the outer block of `SELECT (SELECT group_concat(x) FROM t)` is listable, and
    when `x` holds 1 and 2 this listing gives the two scalar answers `'1,2'` and `'2,1'`.

  The conclusion of the listing law above does not change. Slice 4 added a premise to
  `Query.mem_possibleResults_iff_meaning`: `Query.readerRoot?` gives none for the query, so
  the law is about a query for which dispatch selects no expression root
  (`docs/records/adr-0035-slice-4-changed-claims.md`, "Public laws in slice 4"). The laws
  of the two new sources are `Resolved.Query.outputOn_nested` and the laws of the stage 2
  listing (D11).
- **A new form for the other queries.** `Output.permitted (result : Ranked (List Value))`: one
  permitted result, the canonical form of the run with the default certificate; the meaning
  gives the others. Only a query that the meaning covers at that slice gets this form (D11).
- **Claims on outputs.** Amendment accepted by the owner on 2026-12-02. Slice 2 implements this
  amendment to replace its first rule, which refused universal claims at a permitted output.
  A second amendment of 2026-12-04 follows an external review of slice 2; the owner accepted it on
  2026-12-08: the sample is a direct obligation of a claim at a permitted output, and compiled
  code tests the claims with three-valued tests.
  - The primitive `Output.returnsResult` takes the statement's predicate of permitted canonical
    ranked results. At `.permitted sample`, a property holds exactly when it holds for the
    sample and for each result the predicate permits. Thus no claim holds vacuously for an
    empty predicate, and row presence excludes row absence for each predicate. On a ready
    query, D1 proves that the predicate permits the sample, so the two conditions agree with
    the universal condition alone (`Output.returnsResult_permitted_iff`). At `.rows` it
    holds for the given result. At `.oneOf` the list must be nonempty and each member must
    satisfy the property. At a completion, error or unmodeled output it is false.
  - Row presence, row absence, bag, row and list claims apply this primitive to their respective
    properties. The kernel can decide a query result claim on listed outputs with `decide` or
    `decide +kernel`. The instance uses classical decision only at `Output.permitted`.
    Compiled code cannot call this instance. It uses the tests `Run.testResult`, `Holds.test`,
    `Empty.test` and `Fails.test`, which give `holds`, `fails` or `undecided` with a proof for
    each of the first two. A decidable row property gives a definite outcome on each listed
    result (`Run.testResult_exact`). A permitted sample that fails the property refutes the
    claim. A sample that passes leaves the claim undecided.
  - At `.permitted sample`, `Output.Permits` admits a list exactly when the sample arranges it
    or some ranked result that the statement's predicate permits arranges it. Thus an empty
    predicate does not remove the sample (amendment of 2026-12-04 for issue 524, accepted by
    the owner on 2026-12-05). At a real execution step, `runScriptPermits_of_output` proves that
    the predicate permits the sample, and the two conditions agree with the second alone.
    `Output.Equivalent` takes a predicate for each operand. Successful query outputs are
    equivalent when they permit the same lists. Other outputs keep their equality rule.
    Reflexivity uses the same predicate on both sides. Equal samples alone give no such law.
  - A result claim on a run reads its single statement's predicate. `Sql.run` has the first
    statement and parameters of the program from `Runnable.toSql`, the starting connection and
    the environment. It supplies `runScriptPermits` for that step when it bundles the run.
    A run stores the predicate without a proof that it admits the sample: the claim requires
    its property of the sample directly. The test of a successful result refutes a property
    that fails on that sample and stays undecided when the sample satisfies it.
    The claim on zero or multiple outputs is false. Context observations use the observed step.
    A two-state observation supplies its initial database to the resolved statement's
    `MeaningPermits`. Outputs, replay and conformance predictions keep their data representation.
- **Programs** (`packages/belay/Belay/Sqlite/Programs/`). `Sql.Branch`
  (`Claims/ExecutionBranches.lean`) continues with each observation that `OutputChoice` permits,
  and `Sql.check`, `check_query`, `Sql.SucceedsFrom`, `Sql.ExecutionSucceeds` and
  `OutputChoice.Checked` require the continuation on each branch. With `Output.permitted` as one
  more observation, the continuation would be checked only on the sample, so a claim that is
  false for another permitted result would become provable. Two rules are sound (owner decision
  8):
  - **(p1) Stop.** A step whose output is `Output.permitted` acts as a stopped step, as for
    `.ended`: `Sql.runFrom` and `Sql.Branch` record the stop with one fixed reason, not the
    sample, keep the connection and return no value, so the five predicates above are false at
    it. The decision procedures stay, and
    `Sql.EquivAt` compares two such branches as two programs that stop with the same unmodeled
    reason. Cost: a claim about a later statement, also one that does not read the result, is
    no longer provable. `Sql.runFrom_send` and `Database.run_script`
    (`Scripts/ProgramLaws.lean`) equate the run of a program with `runScriptFrom`, which does
    not stop there, so they get the premise that no step has the output `.permitted`.
  - **(p2) Continue over the permitted outputs.** The model gives, next to `runScriptStep`, a
    predicate of the outputs that a step permits besides its raw output: for a `.permitted`
    execution, `.rows r'.canon` for each `r'` that the meaning of the statement permits
    (`Output.rows` holds a canonical form, ADR 0034 D5). `Sql.Branch` continues with the raw
    output and with each such output, and `Sql.ExecutionSucceeds` and `OutputChoice.Checked`
    require the continuation on each. `OutputChoice` takes the predicate as an argument, as
    `observationProfile` takes its branches, so `packages/belay/Belay/Sqlite/Programs/` reads
    one predicate of the model and no meaning or resolved query. Cost: 14 files there, 1 file
    of `Tooling/Counterexamples/` and 13 files of `tests/surface/` name
    `OutputChoice`. Claims about programs keep their `Decidable` instances: each is classical
    only at `Output.permitted` (`PermittedResults.decideClassically`), so `decide` still closes
    a claim whose steps list their results and fails, with that name in the message, at a
    permitted output. A claim that passes such a step is proved by hand over the predicate.
    The compiled tests are the instances `Check.SufficientTest.check` and
    `Check.SufficientTest.succeedsFrom`. One structural traversal gives the outcome and its proofs: it
    calls `runScriptStep` one time at each execution node that it visits, and it checks the
    continuation separately for each branch that it explores. The postcondition has a test, not a decision, so it can contain
    the row assertions (`Holds.inContext`, `Holds.reached`, `holds`, `holdsSince`). A failing
    branch refutes the claim, also when another branch is undecided. At a permitted step, the
    test checks the continuation of the raw output `.permitted sample`. It leaves each
    branch `.rows result` of a permitted result undecided, also the branch of the sample. The outcome `holds` proves the claim and the outcome `fails` proves its
    negation. The screen of `#sql_check` uses these tests.
  - **Laws of (p2) that compare two steps.** A law whose premise is the equality of the outputs
    of two steps is false with that premise for two queries with the same sample and different
    meanings: `sendStatements_single_observations`
    (`Programs/Claims/SingleStatementObservations.lean`) and
    `DerivedColumnMigration.translatesAt_of_outputs`
    (`Programs/StatementRunLaws/DerivedColumnQueries.lean`). The premise becomes: equal outputs and
    equal predicates of permitted outputs. For an output that is not `.permitted` it is the present
    premise. Slice 2 lists each such law. `Model.Output.choosesResults`
    (`Programs/Reasoning/ExecutionDeterministic.lean`) becomes true for `.permitted`, so
    `Sql.branch_iff_actual` and `Sql.EquivAt.of_one_branch` do not apply to such a step. The model
    proves once that each output of the predicate is an `Output.rows`, so the laws about the shape
    of the selected output need no new premise (reasoned, not checked in Lean).
  - **Scripts.** In both rules `runScriptStep` gets only the new output form. `ranScriptStep`
    (`M/Programs/Scripts/ScriptRun.lean`) is a `match` over the output and gets an arm for
    `.permitted`: the script continues, as after `.rows`. The conformance runner
    (`VerifierConformance/Tooling/Conformance/RunPass.lean`) runs through it, so it predicts
    the later statements after the sample (D10).
- **Other consequences in the code.** `Query.possibleResults`, `possibleOn` and
  `NativeOutput.fits` do not change; outputs read `possibleResults` only for a listable query.
  Amendment of 2026-12-08, which the owner accepted as a record: the listing of stage 2 also
  reads `possibleResults`, and it does not read `Query.listable` of the root (see the listed
  forms above).
  `Output.beq` grows from 25 to 36 cases; each other `match` over `Output`, for example
  `Output.endsRun`, `queryResult` (the sample rows) and `StatementExecution.expand` (one
  execution), gets one case.
- **Bridge laws.** `Resolved.Query.returnsResult_possible`
  (`Tooling/Counterexamples/SelectExecutionRule.lean`) is a law of `Output.ofResults` over
  `possibleResults` and does not change. The laws that give the output of a step from it get the
  premise that the query is listable: `resolvedStepOutput_select` and
  `resolvedStepOutput_select_unordered` (`Programs/Claims/SelectExecutionRule.lean`),
  `Run.send_returnsResult_select`, and the `Run.query_returnsResult_*` laws of
  `Tooling/Counterexamples/` in `packages/belay`. The laws of a query step that fails get the
  premise that the readiness check of D6 gives the error: `resolvedStepOutput_select_overflow` and
  `resolvedStepOutput_select_mismatch` (`Programs/StatementRunLaws/SelectOverflowRule.lean`),
  `resolvedStepOutput_select_mustFail` (`Programs/Claims/SelectFailureRule.lean`), and in
  `packages/belay` its caller `Run.send_mustFail` (`Programs/StatementRunLaws/SelectExecution.lean`)
  and `Run.query_overflow_calmTable` and `Run.query_mismatch`
  (`Programs/Claims/SelectOverflow.lean`). With (p2), the query-result bridges quantify over the same results as
  the branch check. The raw sample branch is covered by D1. A SELECT bridge between a row post
  and a universal result claim therefore needs no listability premise. A post that reads the
  selected output in its execution context still distinguishes the raw output from a concrete
  branch. A rule for a single selected value must cover each permitted value. A finite list of
  values extracted from a sample suffices only for a listed output. For issue 499,
  `sql_run` applies `Sql.check_query_meaning` when its side conditions close. Its goal covers
  each ranked result of the meaning, each arrangement and each output that `Output.Shows`
  relates to its canonical form. A post can read that output in the trace. The rules of `sql_select` are restated
  as laws of the steps of D4.

### D10. Conformance

- **No judge change in the model work.** The prediction format, the judge and the Lean runner
  check do not change, and the pull request with the model work does not change
  `integrity/judge.lock.json`. The runner predicts with the sample, also for `Output.permitted`.
  A permitted native result that differs from the sample more than the judge accepts gives
  `DISAGREE`, which each corpus forbids; a change needs its own judge pull request.
- **New cases.** Each slice adds authored cases for the statements that it newly models. A corpus
  is part of the lock, so these cases, their claims and the new lock are the first of the two
  pull requests of the task (ADR 0011), and the model work is the second. Both are opened when
  the task ends. Exception for slices 3 and 4 (owner decision of 2026-12-06): the model work
  is the first pull request, and the cases, claims and lock are stacked on it.
- **Stability.** The rows of the sample do not change in any slice. A prediction of today changes
  only when the readiness check of D6 refuses the statement, and new predictions appear only for
  newly modeled statements. If a newly modeled statement of a corpus gives `DISAGREE`, the slice
  stops for an owner decision (owner decision 11).
  Amendment of 2026-12-08, which the owner accepted as a record: in slices 3 and 4 a prediction
  of today also changes to unsupported by two rules that are not the readiness check of D6:
  the structural refusal rule and the total-read test (D11, amendment of 2026-12-08). No
  verdict of a frozen corpus changed to `DISAGREE`.
- **One-sided evidence.** Issue 495 stays open: conformance checks the sample, so a model that
  permits too many results passes.

### D11. Slices

One task file and one status file cover the slices. Each commit that changes what a user sees
updates `docs/semantic-subset.md` and the user documentation in the same commit.

| Slice | Content |
| --- | --- |
| 1 | The additions to the bag module (D3) and the generic module `M/Certificates/` with its import test (D8). No other change. |
| 2 | One block without a subquery (D4): its sources are tables, the tables of the initial database (`Source.initialTable`), `json_each` (`Source.each`), pragma sources (`Source.pragma`) or none, and no expression of it has a subquery. In it: the meaning, the certificate arguments, the theorems, the listing law, `Output.permitted` and the program rule (D9), the certainty tests, Level 1 and the finders (D7), the order-reading values (#494 within one block, the group row of #309), the readiness check (D6), the restated bridge laws with the tactic of D9 and the `sql_select` rules, the proof of the exact `sum` test (D4), and the correction of `docs/semantic-subset.md`. `Query.distinctCertain` stops giving `.may` on these blocks. |
| 3 | Derived sources, CTEs, views and compound terms (D5): the nested LIMIT becomes modeled; `sourceCertain` stops removing the source rows and `keepsCertain` stops giving `.may`, on the queries that slices 2 and 3 cover. The error of a failing derived source (D6). The amendment of 2026-12-08 below limits this row. |
| 4 | Expression subqueries (D5): the certificate table of P7 and the contexts that the evaluator builds from it; `firstCertain`, `rowsCertain`, `windowCertain` and `certainCut` stop giving `.may` on the query path and stay as checks on the write paths of D5; `EvalContext.Quiet` and `EvalContext.QuietAt` change together. Slice 4 also deletes `experiments/realizable-results/lean/` and writes into the findings the last revision that builds it. The amendment of 2026-12-08 below limits this row. |
| 5 | Optional, if the owner decides it after slice 4: Level 3 (D7), with its own line budget. |

**What the meaning covers at a slice.** A query with a construct of a later slice is not covered
before that slice: it keeps the present evaluator, flags and output without a change, and it does
not get `Output.permitted`. A flag that a slice changes keeps its present test on each such
query, and refuses there only when that test fails, as today. So `SELECT DISTINCT c COLLATE
NOCASE, (SELECT 1) FROM t` over `'a'` and `'A'` stays unmodeled until slice 4, and `SELECT
DISTINCT (SELECT 1)` stays modeled. For example, `SELECT group_concat(x), (SELECT 1) FROM t`
keeps its output of today until slice 4. So each query has the theorems of D1 before its output
form changes.

**Amendment of 2026-12-07 for the stages of slice 4.** The owner accepted it on 2026-12-08. Slice 4
lands in two stages, and both stages are in the tree.

- *Stage 1.* A root with expression subqueries gets its meaning over shared reads. A subquery
  that reads no enclosing cell has one permitted answer for all enclosing rows. A subquery
  that reads an enclosing cell has one permitted answer for each full prefix of enclosing
  cells, with NULLs added when the row is short. Thus two rows that differ only in a cell
  that the subquery does not read can get different answers. The Sound
  theorem connects each valid certificate table of P7 to such reads. The stage also has the
  Sample theorem and the soundness half of Level 1. These theorems have
  the premise that each table read succeeds for each enclosing row, also for a row that no run
  reads. A decidable test gives the premise for every valid table. The public dispatch keeps
  the answer of the block evaluator, an exact result or an error, only in two cases
  (`ExpressionRoot.answer`). In the first case `Query.plainScans` holds and the context has
  no aggregate of an enclosing query: the root is a plain scan, no nested subquery has a
  fallible call, and each subquery is a plain scan, or the subqueries are qualifying inputs
  of `EXISTS` (`Query.existenceInputs`), or each subquery is a count read with a fixed
  observation (`Query.fixedCountRead`). In the second
  case the block evaluator has an answer that its readiness check accepts (a *ready block
  answer*), the root is listable on its source rows
  (`Query.listableOn`), each structural child has one ranking (`Occurrences.onlyRankings`),
  and the observations of each subquery are fixed. Otherwise it
  gives a permitted output with the sample when the reads are total, the readiness check gives
  a successful end, the run has a ranking and the admission tests pass. Otherwise the output is
  unmodeled when the statement has a ready block answer, and stays as before in each other
  case. The write paths of D5 keep their raw contexts and their refusals.
- *Stage 2.* The Complete theorem, the completeness half of Level 1 and a listing of the
  alternatives for these roots. Before stage 2, the permitted output of such a root gave the
  sample and no listing of the alternatives. The listing of stage 2 is exact where the lister
  returns a list: a result is in the list exactly when the meaning permits it. The lister
  returns no list when the alternatives exceed a work budget of 4,096 units or the root has
  a shape that the lister does not cover. The output then stays the permitted sample. The
  bound is a part of this amendment, and the owner accepted it on 2026-12-08. The earlier
  version of this amendment named an exact listing without a bound.
- *Exception to the paragraph above.* That paragraph requires the theorems of D1 for a query
  before its output form changes. For stage 1, the output form of a root with expression
  subqueries changes with the Sound and Sample theorems only. The Complete theorem stays a
  requirement of slice 4, in stage 2.

Examples with SQLite 3.51.0. On `t(x)` with the rows 1 and 2, `SELECT (SELECT group_concat(x)
FROM t)` gives `1,2` or `2,1` by the scan order; the output was the exact row `1,2`, became
a permitted output with the sample `1,2` in stage 1, and is the list of `1,2` and `2,1` in
stage 2. `SELECT (SELECT v FROM (SELECT 9 AS v, 1 AS k UNION ALL SELECT 3, 1) ORDER BY k)`
gives 9; the output was unmodeled, became a permitted output with the sample 9 in stage 1,
and is the list of 3 and 9 in stage 2. With eight rows in `t`, the first query has 8! orders:
the output stays the permitted sample. On `t(g, v)` with the rows `(1, 9)` and `(1, 3)`,
`SELECT (SELECT v FROM t ORDER BY g)` gives 9 or 3 by the indexes, and stays unmodeled: the
admission tests do not accept a sample of a tied read on a table. The record
`docs/records/adr-0035-slice-4-changed-claims.md` lists each changed output. Issues 530 and 531
list the right outputs that slice 4 loses or weakens.

**Amendment of 2026-12-08: what slices 3 and 4 admit, list and refuse.** The owner accepted
it on 2026-12-08 as a record of the code. It records the code of the two slices where the text of D5, D6, D9, D10, D12 and
D13 says more. Each example is checked with SQLite 3.51.0, and "unmodeled" is
`Output.unmodeled`.

- *Set operators (slice 3).* A compound gets its meaning and a sample only when each set
  operator keeps certain representatives on the sample (`certainCompoundRows` in
  `Compound.admits`, `M/Query/Calm/ExpressionAdmission.lean`). On `t(x TEXT COLLATE
  NOCASE)`, `SELECT x FROM t UNION SELECT 'a'` is modeled for the rows `'a'`, `'a'` and stays
  unmodeled for the rows `'a'`, `'A'`, where SQLite gives `a`. So `keepsCertain` does not
  stop refusing: the gain "compounds over equal rows that differ" of D13 is not reached.
- *A window on a set operator (slice 3).* With a bound window, no `ORDER BY` and an operator
  that is not `UNION ALL`, the compound is admitted only when `windowCertain` holds for the
  rows of the sample. On `t(x)` with the rows 3, 2, 1, `SELECT * FROM (SELECT x FROM t UNION
  SELECT x FROM t LIMIT 2)` stays unmodeled, where SQLite gives 1 and 2.
- *Tied reads of expression subqueries (slice 4).* A subquery whose observation is not fixed
  gets a sample only in three shapes (`ExpressionRoot.checkBodies`): a sorted read of literal
  `UNION ALL` terms (`ExpressionBody.literalUnionRead`), a `DISTINCT` read of one column of a
  table where only the spelling of the kept row changes (`Query.scanSpelling`), and an
  aggregate without `GROUP BY`, `HAVING` and `DISTINCT` in a statement that has a ready
  block answer (stage 1 above). So `firstCertain`, `rowsCertain`, `windowCertain` and `certainCut` still
  refuse on each other query. On `t(g, v)` with the rows `(1, 9)` and `(1, 3)`, `SELECT
  (SELECT v FROM t ORDER BY g)` and `SELECT 3 IN (SELECT v FROM t ORDER BY g LIMIT 1)` stay
  unmodeled, as before this ADR. The gain "ties in subqueries" of D13 is reached only for
  the three shapes.
- *The structural refusal rule (slice 3, added after the external review of 2026-12-07).*
  Before the rule, the block evaluator gave one exact result for an aggregate that reads an
  order of a nested query that SQLite does not fix (issue 494), which was a wrong claim.
  `Query.structuralAnswer` now refuses a statement with a structural child when all of
  these conditions hold: the linked answer gives no answer, the linked tree does not have
  one ranking, and the row order can show (`Query.orderFixed` is false: a nested query has
  an aggregate, `GROUP BY` or `DISTINCT`, or the root has one and is not listable on its
  source rows). The rule also refuses right exact outputs of before. On `t(id, x)` with the
  rows `(1, 3)`, `(2, 1)`, `(3, 2)`, `(4, 1)`:

  | SQL | SQLite | Before | Now |
  | --- | --- | --- | --- |
  | `SELECT group_concat(id) FROM (SELECT id FROM t)` | `1,2,3,4` | exact `1,2,3,4` | permitted, sample `1,2,3,4` |
  | `SELECT json_group_array(id) FROM (SELECT id FROM t)` | `[1,2,3,4]` | exact | unmodeled; since issue 542 (2026-12-08): permitted, sample `[1,2,3,4]` |
  | `SELECT group_concat(a.id) FROM t a JOIN (SELECT id FROM t) b ON a.id=b.id` | `1,2,3,4` | exact | unmodeled |
  | `SELECT json_group_array(id) FROM (SELECT id FROM t ORDER BY id)` | `[1,2,3,4]` | exact | unmodeled; since issue 542 (2026-12-08): permitted, sample `[1,2,3,4]` |

  The result of the last query depends on no choice, as does the result of `SELECT sum(1)
  FROM (SELECT group_concat(x) AS s FROM t)`, which is also unmodeled now. The work of
  [issue 542](https://github.com/vihren-dev/belay/issues/542) tests a parent on the rows of
  its derived source when `Occurrences.onlyRankings` establishes one ranking for the
  child and the child succeeds. It gives the two JSON queries a permitted output. It does
  not cover the `sum(1)` query, where different orders of the child can give different
  bags, and the join, which is
  [issue 545](https://github.com/vihren-dev/belay/issues/545). The record
  `docs/records/adr-0035-slice-3-changed-claims.md` (sections "Exact block results that
  became samples or refusals" and "A NULL alternative that SQLite cannot return") lists
  each changed output. [Issue 534](https://github.com/vihren-dev/belay/issues/534) records
  the statements that the rule does not reach.
- *The total-read test (slice 4).* A root with expression subqueries whose observations are
  not fixed gets an output only when each read succeeds for each enclosing row and each
  valid choice (`ExpressionRoot.totalReads`). A statement that has a ready block answer,
  is in neither of the two cases of stage 1 that keep the block answer, and fails the test
  becomes unmodeled. On `t(x)` with the rows 9223372036854775807, -1, 1,
  `SELECT (SELECT sum(x) FROM t) LIMIT 0` gives no rows in SQLite for each order. It was the
  exact empty result and is unmodeled now. `SELECT 7 UNION ALL SELECT (SELECT 1 LIMIT ?)
  LIMIT 1` without a binding gives 7 in SQLite. Slice 3 gave the list of 7 and NULL, and
  the output is unmodeled now. The record `docs/records/adr-0035-slice-4-changed-claims.md`
  and issues 530 and 531 list these outputs.
- *Decisions that this amendment needed.* The amendment asked the owner to decide on the
  lost right outputs of the two rules (D13, kind ii; the goal file says that a capability
  loss needs an owner decision), and on the three options of issue 538 for the tied reads
  and the set operators that stay unmodeled. The first acceptance of 2026-12-08 covered
  this text as a record of the code only. Later on that day the owner accepted the lost
  outputs for now and selected option (b) of issue 538 ("Further decisions of 2026-12-08"
  in Owner decisions). The corrections of issues 535 and 538 stay open as work.

**Correction of 2026-12-02.** The DISTINCT test before slice 2
(`Query.distinctCertain`) compares only the result rows of a class. It is not sufficient where
the reader sees the order or the sort values of the kept rows: SQLite keeps the member of a class
that its plan reads first, and that member brings its sort values to `ORDER BY`. Probe with
SQLite 3.51.0, table `s(c, g)` with the rows `(1, 3)`, `(2, 2)`, `(1, 1)` and an index on `g`:

| Query | SQLite | First row of each class |
| --- | --- | --- |
| `SELECT (SELECT DISTINCT c FROM s ORDER BY g)` | `1` | `2` |
| `SELECT 1 IN (SELECT DISTINCT c FROM s ORDER BY g LIMIT 1)` | `1` | `0` |
| `SELECT c FROM (SELECT DISTINCT c FROM s ORDER BY g) LIMIT 1` | `1` | `2` |
| `SELECT group_concat(c) FROM (SELECT DISTINCT c FROM s ORDER BY g)` | `1,2` | `2,1` |
| `SELECT DISTINCT c FROM s WHERE (SELECT 1) ORDER BY g` | `1`, `2` | `2`, `1` |
| `INSERT INTO u(c) SELECT DISTINCT c FROM s ORDER BY g` (rowids) | `1:1`, `2:2` | `1:2`, `2:1` |

The model resolves none of these queries: resolution refuses an `ORDER BY` key of `SELECT
DISTINCT` that is not a result column (`RestrictionKind.distinctOrderBy`, ADR 0018, slice 3).
The two tests agree when the output cells determine the sort values. Resolution alone does
not guarantee this for a grouped query. A grouping expression in a result column can read
the first row of the group while its sort expression reads the row selected by an extremum.

Corpus 59 includes a query that passes resolution. Table `s(c TEXT COLLATE NOCASE, g, n)`
contains `('A',2,2), ('A',1,0), ('a',1,2), ('B',3,2)` in rowid order. The inner query is
`SELECT DISTINCT +c AS k, max(n) FROM s GROUP BY 1,g ORDER BY +c COLLATE BINARY`.
The two A groups project the same cells. Their maximum rows give different binary sort keys.
An outer `SELECT group_concat(k)` reads the order. The pre-slice model gives `A,B`.
SQLite 3.51.0 gives `B,A`. When the two rows of group 1 are inserted before group 2,
both give `B,A`. The test of whole records refuses the order claim in both cases.
An outer `EXISTS` over the same query still gives 1.

From slice 2 on, these readers read the test of the records
(`Query.distinctRecordsCertain`) also on the queries that the meaning does not cover: a query
statement, `INSERT … SELECT`, a derived source, a CTE, a view, a scalar subquery and `IN` with
`LIMIT` or `OFFSET`. The readers that see only the kept rows as a bag keep the test of the rows
(`Query.distinctRowsCertain`): `EXISTS`, `IN` without `LIMIT` and `OFFSET`, and the query step
of a trigger program. For a term of a compound the two tests agree, because a term has no `ORDER
BY`. The control cases of corpus 59 record the scalar subquery, `IN` with
`LIMIT`, the derived source with `LIMIT` and `INSERT … SELECT` of the table, and `IN` without a
window, `EXISTS` and a trigger step over the same rows, all refused by resolution. The recorder
cannot record a query statement whose `ORDER BY` key is not a result column, so the statement of
the table has no case.

### D12. What each slice shows

- **Slice 1.** The modules build with no `sorry`, and the import tests of both modules pass.
  Small examples, decided by `decide +kernel`, show each new operation and each combinator, and
  show Level 1 and the bounded search on a step of the examples. The predictions and the
  verdicts do not change. The examples of the combinators and of Level 1 on an example step are
  the evidence of slice 1 at its time: the amendment of D8 for issue 524 removed the combinators.
  The finder examples in `tests/model/Queries/Steps/Finders/` show the bounded search, and the block
  examples of slice 2 (`tests/model/Queries/Steps/BlockCheckExamples.lean`) show the present Level 1
  check.
- **Slice 2.** The theorems of D1 and the listing law hold for each block of the slice (D11: no
  source and no expression of it is a subquery), and Level 1 has its law. Kernel examples show
  `group_concat` over a tie, a grouping term over `'a'` and `'A'` under `NOCASE` and over JSON
  and text, DISTINCT under `NOCASE`, `min` over a tie, and `sum` over `MAX_INT, 1, -1` (refused),
  over `MAX_INT, 1` (the error) and with `LIMIT 0` (empty); a certificate that the decoder of
  `group_concat` gives, one that the search gives for a choice that the result does not show (an
  aggregate that `HAVING` reads), a search that stops at its limit, each checked by Level 1; a
  proof that a result is not permitted; and the program rule. Authored cases, recorded from
  native SQLite, cover each newly modeled shape; the mutants of
  `conformance/possible_result_mutants.py` are still killed. A verdict changes only for a
  statement that D6 refuses, and from `MODEL_UNSUPPORTED` to `AGREE` for a statement that the
  slice newly models (owner decision 11 for a `DISAGREE`). The slice lists these, and each test
  and claim that changes under D9 with its restatement (owner decision 13).
- **Slice 3.** The theorems hold for nested blocks. Authored cases cover the nested LIMIT of #309
  and `UNION` under a collation. A kernel example shows that Level 1, with a certificate, accepts
  SQLite's `1, 2` for the flattened LIMIT, and another shows an ORDER BY in a derived source with
  an outer `group_concat` (#494). A kernel example shows that the query of D6 with the skipped
  `UNION ALL` term is refused.
  Amendment of 2026-12-08, which the owner accepted as a record: the authored case of `UNION`
  under a collation (`nested-union-certain`) has only equal rows with one spelling. The case
  with the rows `'a'` and `'A'` (`nested-control-union-spelling`) is a control with the verdict
  `MODEL_UNSUPPORTED` (D11, amendment of 2026-12-08).
- **Slice 4.** The theorems hold with expression subqueries. Authored cases cover a scalar and an
  `IN` subquery over a tie, correlated and uncorrelated. Kernel examples show one answer of an
  uncorrelated subquery for all outer rows, and each row of the first tie group of a scalar
  subquery with a certificate. Each write path of D5 refuses what it refuses at the start.
  Amendment of 2026-12-08, which the owner accepted as a record: the four authored cases
  (`expression-tie-*` in `conformance/authored_expression_results.py`) have a tie between
  literal `UNION ALL` terms. A tie between rows of a table stays unmodeled (D11, amendment of
  2026-12-08), so no authored case covers it as modeled.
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
| 1 | +450 to +750 (bag module +300 to +450, `M/Certificates/` +150 to +300) |
| 2 | +900 to +1,700, of which +200 to +400 for the program rule (p2) |
| 3 | +250 to +450 |
| 4 | +250 to +450 |
| Total of slices 1 to 4 | +1,850 to +3,350 |
| 5 (optional) | not estimated; decided with the slice |

The experiment needed 242 code lines over its own small evaluator; the model has more clauses
and the bridge laws of the surface. ADR 0034 measured 1,952 lines against an estimate of 770 to
1,020, so these guesses can also be low. An external review guessed +3,500 to +5,000 for the
revision before this one, which had laws for the decoders and the search; this revision has
none (D7). Each slice records measured counts with the counter of the
goal. The guesses are not a limit: the owner decided on 2026-11-30 that the
simplification goal does not gate this ADR, so a slice that ends above its part records the
count and continues. The three additions of that day (the tactic of D9, the proof of the `sum`
test of D4, the error of a derived source of D6) are not in the guesses.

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
  The correction in D11 can narrow a claim when equal outputs carry different sort values
  and the reader observes their order. The grouped probe in D11 corrects such a claim.
- **(ii) Losses from conservative tests.** A statement whose result depends on no choice gets
  `Output.permitted` or becomes unsupported because a certainty test (D4) or the readiness check
  (D6) is conservative. Example: `total` over `MAX_INT, 1, -1` gives 2^63 in each order
  (`search7.py`), but a test that treats an order that overflows as a choice fails. Slice 2
  lists each such statement of the tests and corpora.
  Amendment of 2026-12-08, which the owner accepted as a record: slices 3 and 4 add losses of
  this kind from two rules that are not a certainty test or the readiness check: the
  structural refusal rule and the total-read test (D11, amendment of 2026-12-08). The gains
  of the table below are also smaller: "compounds over equal rows that differ" (M07) is not
  reached, and "ties in subqueries" (M08) is reached only for the shapes that the amendment
  lists (issue 538). For kind (i), an order-reading aggregate over a derived source (#494)
  gets `Output.permitted` only where the linked answer has an answer, and becomes
  unsupported in each other case.
- **(iii) Stronger premises.** A law that extracts a finite list of all selected values needs listability
  (D9). The SELECT bridge for a property of the returned rows covers permitted outputs.
  With (p2), the decision procedures of programs get the premise that no step has the output
  `Output.permitted`, and the laws that compare two steps get the premise of equal predicates;
  (p1) instead removes claims about the statements after such a step and adds a premise to
  `Sql.runFrom_send` and `Database.run_script`.

The goal also says: "Record both a direct loss and any consequential losses in other groups",
and "Unverified retention is recorded as unknown and earns no point until checked". The rows
from S02 to S05 of the table are consequential. They come from a reading of the laws that D9 names,
not from a list of each claim of the group; slice 2 makes that list.

| Group | Gains | (i) | (ii) | (iii) or (p1) |
| --- | --- | --- | --- | --- |
| M07 (aggregation, grouping, DISTINCT, compounds, ordering, windows) | DISTINCT and compounds over equal rows that differ | order-reading aggregates, `min`/`max`, group row, `sum` overflow | possible | none |
| M08 (subqueries, derived sources, CTEs, views) | nested LIMIT, ties in subqueries | order-reading values over a derived source (#494) | possible | none |
| M10 (JSON) | none | JSON group aggregates | possible | none |
| S04 (claims over every database, essential) | none | one-value claims | through M07, M08, M10 | bridges to a finite listing still need listability |
| S03 (programs), S06 (complete-execution equivalence), essential | none | claims through the `query` bridges on a query of (i) | through M07, M08, M10 | equal predicates for (p2) laws that compare two steps, or (p1) narrower domain |
| S02 (databases, essential) | none | none found | none found | with (p1): the premise on `Database.run_script`, so `Database.run` stops before a later write that the script does; with (p2): query result decisions reduce in the kernel on listed outputs, and compiled callers use the three-valued tests of D9, which are exact on listed outputs |
| S07 (fresh-run claims) | none | only if the permitted results invalidate row presence | through M07, M08, M10 | none found |
| S08 (migration patterns) | none | none found | through M07, M08, M10 | laws that give `Migration.QueryPreserves` or `Migration.QueryTranslates` from equal outputs of two steps: equal predicates, or (p1) narrower domain |
| S09 (effect rules and automation) | none | none found | through M07, M08, M10 | a rule using a finite list of selected values needs listability |
| S10 (query laws) | none | none found | through M07, M08, M10 | equal predicates on `DerivedColumnMigration.translatesAt_of_outputs` |
| S05 (counterexamples) | unknown | unknown | unknown | unknown: the `Run.query_returnsResult_*` laws get the listable premise; the replay is not analysed |

The amendment removes the loss caused solely by refusing a universal claim at a permitted
output. It restores the design of the SELECT result bridge for S03 and of row presence for S04
and S07. For S08 it restores equivalence of an output with itself under the same meaning.
S09 can state insert readiness for every permitted ID without a listability premise.
These are design effects. The slice record counts a restored claim after its proof compiles.

Before the amendment, under the rule as written, each group with an entry in (i), (ii) or (iii) scores zero: M07, M08,
M10, S03, S04, S06 and S07 to S10. S05 is unknown and earns no point until checked. So with (p2) at
most 19 of 30 groups score and three essential groups are lost. With (p1), S02 also scores zero: at
most 18 groups, and four essential groups are lost. The goal fails with each rule. A restatement
over the meaning does not make the claims of (i) "remain derivable": they are false for SQLite. ADR
0034 decision 4 is a related precedent: the owner counted S04 and S06 as retained when claims that a
result without ORDER BY is one sorted list were restated on bags, for ADR 0034 only. The owner
decided on 2026-11-30 (decision 13): the capability score does not gate this ADR, and the losses
of this section are accepted under the present rule, without a change of the rule or the thresholds
of the goal document. The approval statement of that document records this decision with its date
before slice 2 begins, and the milestone record of each slice there gives the losses measured by
then. One requirement stays, for the users of the claims: slice 2 lists each claim and test that
changes, with its restatement over the meaning.

## Consequences

- **More statements are modeled** (D5, D13 gains), and a statement whose failure depends on a
  choice becomes unsupported (D6).
- **One answer stays.** The runner predicts the sample (D10).
- **Claims become weaker where SQLite is free** (D9), and the capability losses of D13 are accepted
  (owner decision 13).

## Alternatives considered

**Keep the bags at the end and add more checks.** Each order-reading value would get a certainty
check, as `distinctCertain` today. This makes the queries of #494 unmodeled instead of correct,
each new shape needs a new check, and no theorem says that the checks are complete.

**A computed listing of all permitted results.** The version of 2026-11-29. A listing can have
`n!` members and needed a runner limit and a second judge rule. The owner's purpose is to reason
about the set (Overview).

**The meaning defined from the certificates.** The meaning would be `∃ c, Valid c ∧ run c = r`,
so soundness and completeness would hold by definition, and the laws of bags would be lemmas.
Then nothing checks `Valid`: a validity that is too narrow makes the meaning too narrow, and a
universal claim over it becomes provable and false for SQLite. With two definitions, such an
error fails the law of its step (D1).

**A verified automatic check.** The revision before this one gave Level 2 three answers
(`permitted`, `notPermitted`, `unknown`) with laws for each decoder and for the search. Each
decoder law depends on the exact bytes that a function writes (the record, 2a), and four review
rounds found new errors in these rules. A finder without a law gives the same certificates, and
Level 1 checks them (D7).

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
- **The claim-proof tactic** of the pilot record of #488, and a tactic that runs a finder and
  writes its certificate into the proof (D7).
- **A model of doubles**, with which the model can prove laws of REAL arithmetic. Whether `total`
  and `avg` over integers read the order is open. `search8.py` finds no case in lists of at most
  200 inputs, and `search9.py` finds none in five lists of 4.7 to 8.4 million integers, three
  orders each. The reasoning of the record holds for at most about 2^21 inputs, and an external
  review reports two orders of about 8.4 million integers whose totals differ. A candidate
  for the model of doubles: addition and the other operations with round-to-nearest-even over
  the bits that `Value.real` already holds, as `realScaled` reads them, checked against native
  SQLite by the corpora. Then the kernel evaluates each run, and a law for `total` with a limit
  of the number of inputs can be stated. Its size and its effect on the present `Float` code
  are not analysed.
- **One choice for equal aggregate calls** of a block (D2).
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
  in three levels (D7). Decision 14 (a) of the same day replaces
  Level 2 with finders without laws.
- The judge slice is removed: no change of the prediction format or the judge. The pull request
  with the model work does not change the lock; the pull request with the new cases does (D10).
- The code-structure rule (D8).

**Decided by the owner on 2026-11-30, after the third external review.** The recommended option
of each of the decisions 1, 2, 5, 7, 8, 10, 11 and 14 of the list below: for decision 8 the
form (a) with the program rule (p2), and for decision 14 the option (a). Decisions 9 and 12 then
do not apply. Decision 6: the guesses of D13 are accepted, without a stop when a slice ends above
its part. Decision 13: option (d) without a change of the threshold or of the essential groups.
The simplification goal does not gate this ADR; the list of the changed claims with their
restatements stays required (D13). Three additions to the slices: the tactic for the bridge law
of `Output.permitted` (D9, slice 2), the proof of the exact `sum` test (D4, slice 2), and the
error of a failing derived source (D6, slice 3). The owner accepted the ADR. These issues record the
costs of the decisions: [498](https://github.com/vihren-dev/belay/issues/498) (for a query that is
not listable, no function shows that a result is not permitted),
[499](https://github.com/vihren-dev/belay/issues/499) (program proofs with rule (p2)),
[500](https://github.com/vihren-dev/belay/issues/500) (the wide meaning and the sample),
[501](https://github.com/vihren-dev/belay/issues/501) (conservative certainty tests) and
[502](https://github.com/vihren-dev/belay/issues/502) (failures that depend on a choice).

**Decided by the owner on 2026-12-06, for slice 3.**

- Decision 11 for the query of corpus 59 that D11 describes (a nested `DISTINCT` that keeps
  one of two rows with different sort values): its shape stays refused until a judge or
  evaluator change. [Issue 527](https://github.com/vihren-dev/belay/issues/527) records it.
- The condition of D6 for a derived source that fails, as D6 now states it.
- The model pull request of slices 3 and 4 comes first, and the judge pull request with the
  new cases, claims and lock is stacked on it. This is an exception to the order of D10, as
  for slice 2.
- A long-term goal, outside this ADR: the sample of the evaluator is the result that SQLite
  gives. The meaning over bags serves the claims that follow the documentation, and the
  conformance tests use the sample.
  [Issue 526](https://github.com/vihren-dev/belay/issues/526) records the goal and the known
  differences.

**Decided on 2026-12-08.** The owner accepted, as a record of the code, the amendment of
D11 of 2026-12-07 (the two stages of slice 4 and the bound of 4,096 units of the listing) and
the amendment of 2026-12-08 in D3, D5, D6, D9, D10, D11, D12 and D13. The full-prefix key of
slice 4 stays until the work of issue 535, and the shapes that stay unmodeled stay until the
decision of issue 538.

**Further decisions of 2026-12-08.**

- The second amendment of D9 of 2026-12-04 is accepted, with its effect on compiled code:
  the three-valued tests are exact on listed outputs and can only refute a claim at a
  permitted output.
- Issue 538: option (b). The judge checks that the native result is in the meaning, with a
  finder and then the proved check, for the tied reads on tables and the set operators over
  equal rows that differ. The finder fixes come first (issues 543 and 536). The judge change
  is its own pull request (ADR 0011), and it states the verdict for the case that the finder
  gives no certificate within its limit.
- The lost and weakened outputs of the total-read test and of the listing of slice 4 (issues
  530 and 531) are accepted for now. The issues stay open. The fix of issue 530 waits for
  the pilot of proposal 1 of [issue 544](https://github.com/vihren-dev/belay/issues/544).
- The right outputs that the structural refusal rule lost (the fix of issue 494) are
  accepted for now. Issues 542 and 545 record the work that brings them back.
- A statement that fails in some valid orders and gives a result in others keeps the
  refusal of D6. Proposal 3 of issue 544 (errors in the meaning) gets no pilot now.
- The order of the pull requests (the model first, the judge change on top) is approved as
  an exception to D10 for slices 2, 3 and 4. D10 does not change.
- The work order after these decisions: issue 543, issue 542, then the pilot of proposal 1
  of issue 544.

**Slice 5 (owner decision of 2026-12-08).** Slice 5 (Level 3) does not start now. It gets
no line budget. A rule that the row count of a derived source is the same for each order
gets no separate issue: it stays as the open case of
[issue 542](https://github.com/vihren-dev/belay/issues/542) (`SELECT sum(1) FROM (SELECT
group_concat(x) AS s FROM t)`, unmodeled). A later start of slice 5 needs a new owner
decision.

**The list.** The numbers continue the list of 2026-11-29. No decision of this list is open.

1. **The meaning.** The wide meaning of the documentation (D2, recommended), or a realizable
   meaning that follows SQLite's plans.
2. **The sample.** The present evaluator (D1, recommended), or a sample that follows SQLite's
   transformations, such as the flattener.
3. **The judge.** Superseded: the judge slice is removed (2026-11-30).
4. **Large outputs.** Superseded with the listing; decision 8 replaces it.
5. **`pick` and emptiness.** Primitives, or derived (recommended): `Bag.pick b` is
   `fun a => a ∈ b` and emptiness is `b.card = 0`. Slice 2 adds a primitive only if a proof needs
   it.
6. **Line budget.** Accept the guesses of the table of D13 for slices 1 to 4, with a stop for an
   owner decision when a slice ends above its part (recommended), or fix a lower budget and
   narrow the slices.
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
     the permitted outputs. Recommended: (p2), because it keeps the claims that do not read the
     result; its costs are in D9 and D13 (kind iii).
9. **The default search limit of Level 2** (D7). Only without decision 14: with finders, the
   limit is an argument that no theorem reads. Recommended then: 1,000 evaluations of Level 1.
10. **Level 3** (D7). Decide after slice 4, from the measured counts and the cases that the finders
    give no certificate for (recommended), or plan it now as slice 5 with a budget.
11. **A newly modeled statement of a corpus that gives `DISAGREE`** (D10). The owner chooses for
    its shape (recommended): it stays refused until a judge change, or a judge pull request comes
    first. Or: the runner gives no prediction where a present flag would refuse, so newly modeled
    statements get no conformance evidence.
12. **The required cases of Level 2 completeness** (D7). Only without decision 14: each choice
    visible or hidden with a certainty test that holds, or a wider set, for example the row of a
    group.
13. **Capability accounting and the scoring rule** (D13). Under the rule as written the goal
    fails. The options, each with what it covers:
    - (a) Amend the rule for kind (i) only. Proposed text: "A claim that one result is certain
      where SQLite permits more than one is not part of a baseline capability. Its restatement
      over the permitted results, or the refusal of a statement whose outcome SQLite does not
      fix, is no loss." Kinds (ii) and (iii) stay losses, so S03, S04, S06 and S07 to S10 still
      score zero.
    - (b) Amend for kinds (i) and (ii): add "A statement whose result does not depend on a
      choice and that a conservative certainty test or readiness check gives as
      `Output.permitted` or unsupported is no loss, when slice 2 lists it." Kind (iii) stays a
      loss, so S03, S04, S06 and S08 to S10 still score zero.
    - (c) Amend for kinds (i), (ii) and (iii) (recommended, with (p2) of decision 8): add "A
      premise that a query is listable, that no step of a program has the output
      `Output.permitted`, or that two steps have equal predicates of permitted outputs, is no
      loss when each claim that loses it has a restatement over the meaning." With (p1), the claims
      that (p1) removes are in none of the kinds, so S02, S03, S06 and S08, and each other group
      with a claim about a statement after such a step, still score zero. The amendment says what is
      no loss; whether each group scores is checked when slice 2 lists the affected claims.
    - (d) Approve the losses under the present rule. The goal then fails unless the owner also
      changes the success threshold or the essential groups.
    - (e) Reject the losses. Slices 2 to 4 then do not start, and this ADR needs a meaning that
      keeps the present single results, not the wide meaning that decision 1 recommends.
14. **Level 2 without laws** (D7). It changes a part of the decision of 2026-11-30 on the three
    levels.
    - (a) Finders without laws, each certificate checked by Level 1 (recommended, as D7 is
      written). A result is shown as permitted as before. Cost: no function answers
      `notPermitted` for a query that is not listable; a client proves it with the laws of the
      steps, or Level 3 adds checked refusals.
    - (b) The three-valued check of the revision before this one, with a law for each decoder
      and for the search (Alternatives considered). Decisions 9 and 12 then apply, and the
      guesses of D13 grow.
