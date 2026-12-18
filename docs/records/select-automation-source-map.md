# SELECT proof automation: source map

Date: 2026-10-28; reconciled 2026-10-29, 2026-11-06, 2026-11-28 (the sort) and 2026-11-28 (the window law). Source baseline: main
`84c0d779`, after ADR 0025, ADR 0026, ADR 0030 and ADR 0031.
Audience: designers and reviewers. This inventory supports
[ADR 0027](../adr/adr-0027-compositional-select-proofs.md) and its
[acceptance contract](select-automation-acceptance.md).
It distinguishes existing model definitions and laws from proposed proof rules.
It makes no new claim about agreement with native SQLite.

## Resolved constructor inventory

[QueryForm][query-form-shared-resolved] defines the query, sources and joins.
[QueryTests][query-form-queries-evaluation] checks which sources a query reads.
[ResolvedExprForm][expr-form] defines expressions, aggregates and output columns.
Surface CASE, aliases, USING, NATURAL, views and CTEs are resolved into these
forms; they are not additional constructors of `Resolved.Expr` or `Source`.

| Type or field | Existing cases | What a decomposition must retain |
| --- | --- | --- |
| `Source` | `table`, `initialTable`, `each`, `subquery`, `pragma` | Current/initial database origin; source fault; derived-query index and width; enclosing cells |
| `JoinKind` | `inner`, `left`, `right`, `full` | ON truth, duplicate matches and unmatched rows with NULL extension |
| Empty source list | SELECT without FROM | The initial source is one empty row, not no rows |
| `Expr`, data | `column`, `literal`, `parameter`, `aggregateValue` | Positional reads, missing-value defaults and group context |
| `Expr`, logic | `compare`, `and`, `or`, `not`, `isNull` | Affinity, collation, three-valued logic, value and fault |
| `Expr`, computation | `arithmetic`, `cast`, `coalesce`, `inList` | Modeled conversions, NULL behavior and evaluation demand |
| `Expr`, functions/context | `json`, `date`, `scalar`, `now`, `counter` | Existing function families, argument order, clock and known counters |
| `Expr`, nested queries | `exists`, `inQuery`, `subquery` | Outer-row dependence and the certainty condition of each consumer |
| `Arguments` | `nil`, `cons` | Argument values and faults in written order |
| `Aggregate`, counting/extrema | `countRows`, `count`, `min`, `max` | Empty and NULL inputs; extrema collations and representative values |
| `Aggregate`, numeric | `sum`, `avg`, `total` | Modeled summation, empty inputs and overflow |
| `Aggregate`, collection/text | `jsonGroupArray`, `jsonGroupObject`, `groupConcat` | Input order, JSON binary flag, labels and per-row separator |
| Resolved `Output` | `scalar`, `aggregate` | Scalar evaluation on the source row, or on `Query.groupRow` for a group (the first row for a column in `firstRowColumns`); whole-group aggregate evaluation |
| `SortKey` | `expression`, `output` | Hidden sort values or output index; each term's direction/collation |
| `Query.distinct` | `none`, `some collations` | Per-column comparison and representative certainty; this is not a Boolean |
| Compound operators | `unionAll`, `union`, `intersect`, `except` | Left-to-right combination, multiplicity, collation and run ending |
| Window | Literal fields and optional parameter indexes | Binding, conversion failure, OFFSET/LIMIT order and permitted tie cuts |
| `Query.deciding`, `Query.firstRowColumns` | `Option Aggregate`, `List Nat` | The deciding `min`/`max` call (`Aggregate.minOrMax`) and the result columns that read the first row of the group (ADR 0030 D5) |

`Query` also retains sources, filter, aggregate flag, grouping terms, columns,
names, order terms, outer width, indexed aggregates, HAVING and optional compound.
A compound stores its first term index, operator/index chain and collations.
A grouping term is any resolved expression with its collation; resolution reads
it in `Scope.ownSources` with the operand rules of `WHERE` after the grouping
checks, and an integer or alias term has its own rule (ADR 0030 D4).
The expression inventory above includes all 21 constructors; the aggregate
inventory includes all 10. Function families remain parameters of their rules:
coverage does not require automatic solution of every function-specific fact.

## Existing laws and required extensions

Names in this table are existing declarations. Required extensions describe the
general interfaces that ADR 0027 proposes; the table does not assert that no
special-case theorem elsewhere can help prove them.

| Phase | Existing reusable declarations | Required extension |
| --- | --- | --- |
| Source lookup | `Database.table_of_findTable` in [StoredPositionLaws][database-lookup], `Query.source_first` in [FirstTableSourceLaws][table-laws]; `Query.source_none` in [JoinedSourceLaws][joined-source]; `Query.source_two_tables` in [TwoTableSourceLaws][two-sources]; `Query.source_derived`, `source_derived_uncertain` in [DerivedSourceLaws][derived-rules], `windowCertain_unwindowed` in [SelectDerivedRulesLaws][derived-window]; `Query.source_pragma`, `source_each`, `source_each_fault` in [PragmaAndEachSourceLaws][source-rules] | Collection specifications for every source constructor and the source fold |
| Joins | `sourceRows_width`, `joinRows_width` in [JoinedSourceLaws][joined-source]; `joinMatches_width`, `joinRow_width`, `joinRows_left_keeps`, `joinRows_right_keeps` in [QueryJoinLaws][join-laws]; `joinRows_inner`, `joinRows_left`, `joinRows_right`, `joinRows_full`, `joinRows_inner_length` in [SelectJoinRules][join-rules] | Matched/unmatched collection rules retaining multiplicity and outer cells |
| Expressions | `Expr.eval_column`, `eval_parameter`, logic and nested-query equations in [ExprEvalLaws][expr-laws]; `Expr.evaluate_withSubqueries` in [ExprContextLaws][context-laws] | Value/fault rules for each constructor with explicit context premises |
| Subqueries | `EvalContext.statement_subqueries`, `statement_one`, `Query.subqueryRun_clean`, `subqueryRun_of_faultless` in [StatementSubqueryLaws][subquery-rules], `results_eq_nil_iff_plain`, `results_plain_unordered`, `windowCertain_of_short` in [SelectSubqueryRulesLaws][subquery-results] | Run rules for each outer row, with the emptiness, first-column and first-value facts that EXISTS, IN and a scalar subquery read |
| Filter | `mem_filtered` in [QueryLaws][query-laws] | Complete-collection and cardinality rules, beyond unary membership |
| Group | `groups_eq_fold`, `groups_short_iff_pairwise`, `groups_long_iff_repeated` in [GroupsPairwise][group-laws]; `Query.groupRow`, `Aggregate.decidingRow` in [GroupRow][group-row], `groupRow_none` in [GroupRowLaws][group-row-laws] | Partition, multiplicity and group-row rules for arbitrary group predicates and expression keys |
| Aggregate | `Query.possibleResults_ungrouped`, `Query.fails_ungrouped` in [UngroupedQueryRules][ungrouped-rules]; `Resolved.Query.aggregateOf` in `AggregateSelectResolution` sets the deciding call | Grouped, multi-output and aggregate-expression composition for every aggregate |
| Projection | `Query.results_plain_unordered` in [SelectSubqueryRulesLaws][subquery-results] | Characterization of general `records`, including HAVING and hidden sort keys |
| DISTINCT/compound rows | `Resolved.mem_of_mem_distinctRows`, `CompoundOperator.except_combine_eq_nil` in [ExceptCombineLaws][except-laws]; `distinctRows_rules`, `mem_distinctRows_iff`, `combine_pairwise`, `mem_union_combine`, `mem_intersect_combine`, `mem_except_combine` in [SelectCompoundMembership][compound-membership] | Record DISTINCT and every compound operator, with certainty premises |
| Compound runs | `Compound.ending_done`, `chainEnd_done`, `stepEnd_done`, `Compound.rows_unionAll` in [SelectCompoundRules][compound-rules]; `Query.perm_of_mem_possibleResults_compound`, `Connection.SelectReady.of_compound` in SelectCompoundReady ([SelectCompoundReadyLaws][compound-ready-queries-evaluation], [Execution/Dispatch/SelectCompoundReadyLaws][compound-ready-programs-statementrunlaws]); `Run.query_returnsResult_compound` in [SelectCalmExecution][calm-execution] | Ending, readiness and result rules of a compound statement |
| Sort | `Bags.stableSort_perm` in [Sample][bag-sample]; `sort_perm`, `sort_sorted` in [QueryLaws][query-laws] | Transfer of collection predicates and observable ordering facts |
| Window | `Query.bindWindow_literal`, `bindWindow_some` in [QueryWindowLaws][window]; `slice_sublist` in [SelectWindowRules][window-rules]; `resolvedStepOutput_select_mismatch` in [SelectOverflowRule][overflow-rule]; `Run.query_mismatch` in [SelectOverflow][overflow-execution] | Parameter/error and tie-boundary rules, not only a representative list slice |
| Alternatives | `Query.exists_arrange_results`, `possibleResults_ne_nil`, `card_toBag_of_mem_possibleResults` in [PossibleResultsLaws][possible-laws] | Transfer of arbitrary predicates to every permitted result |
| Output construction | `Output.ofResults_listed`, `Output.listed_iff` in OutputResultsLaws ([Execution/Claims][output-laws-programs-claims], [Execution/Claims/CounterexampleOutputResultsLaws][output-laws-tooling-counterexamples]) | Successful-result predicates and their nonempty-alternative bridges |
| Execution | `resolvedStepOutput_query`, `resolvedStepOutput_query_source` in [QueryOutputFacts][output-facts] and `Query.described` in [NestedDispatch][nested-dispatch]; `Sql.check_query_select` in [ReadStepRule][read-rule]; `Connection.SelectReady.of_faultless` in [SelectCalmRule][calm-rule]; `Run.query_returnsResult_faultless` in [SelectCalmExecution][calm-execution]; `Sql.check_query_of_step_rows` in [SelectContextExecution][context-execution], with `ExecutionContext.HasCatalog` and `select_resolution_of_same_catalog` for a read after a write | General phase-to-execution adapters retaining actual readiness and context |

The pure pipeline already exists: [QueryEval][query-eval] supplies filtering,
grouping and aggregates, and the bag module's [Sample][bag-sample] supplies sorting; [QueryResults][query-results] supplies records,
DISTINCT and results. [QueryRun][query-run] supplies faults and window binding.
New characterization lemmas can expose fused phases without replacing evaluators.

## Conditions that rules must preserve

- Table presence is distinct from row width and column constraints.
  `Query.source_first` sets a width field but does not prove `Table.RowsWide`.
  Missing positional cells can read NULL. Outer joins can add NULL even for a
  source column constrained NOT NULL. See [QueryJoins][joins].
- Without GROUP BY, aggregation has one group even on empty input. Explicit
  GROUP BY can have zero groups. Grouped scalars, `HAVING` and the sort keys read
  `Query.groupRow` under `Query.groupContext`: the row of the deciding `min` or `max`
  call, else the first row; the result columns of `firstRowColumns` read the first
  row. This is one modeled result; where SQLite's plan decides the row, native SQLite
  can differ (ADR 0030 D5, issue #309). Collation-equivalent keys need not be equal raw
  values; no raw-equality or permutation-invariance premise follows from that
  equivalence alone. See [QueryResults][query-results].
- `distinctRecordsCertain` requires the records of SQL-equal output rows to be identical
  values, with their sort values.
  [CompoundRows][compound-rows] has corresponding `keepsCertain` checks.
  Uncertain representatives become `.may`; pure chosen rows do not certify
  a successful statement.
- [Subqueries][subqueries] and [SubqueryContext][subquery-context] distinguish first-cell certainty, first-column
  multiset certainty and complete-row multiset certainty. Scalar, IN and FROM
  consumers use different conditions. A derived source also needs no fault and
  `RunEnd.done`. `EvalContext.Quiet` omits complete-row certainty and the ending.
  The outer prefix is padded/truncated to `Query.outer`; it is not sibling data.
- [CompoundRun][compound-run] retains operator-specific execution demand.
  A full UNION ALL limit skips later terms; empty left EXCEPT/INTERSECT operands
  can skip the right term. Window conversion and failures after earlier rows
  affect the ending. Requiring every operand to succeed is only a sufficient rule.
- [QueryOutputCases][output-cases] provides `Query.outputOn_clean` with only
  `run.fault ≠ .must`; this permits `.may`. Execution also needs statement
  readiness, including plain nested subqueries and no `.may` source/run faults.
  Missing source rows and missing bound windows require their actual branches.
- [PossibleResults][possible-results] and [PossibleOn][possible-on], together with the normal form of
  [RowOrder][row-order], normalize tie groups and enumerate window choices. The normal representative belongs to the alternatives, and all have
  its length. Neither fact transfers arbitrary collection predicates by itself.
  These observations do not enumerate every physical row permutation.
- [OutputChoice][choices] includes the raw `.oneOf` wrapper and each concrete
  `.rows` choice. Their reached traces differ. [Run][run] stores one actual
  execution and omits parts of the full execution context. Its observation
  predicate cannot certify arbitrary output-dependent program continuations.

Resolver restrictions remain separate from proof-search limits. Examples are
bare aggregate columns, fallible calls consuming aggregate values, a subquery or an
alias inside a grouping term, and grouped SUM with a window. See
[QueryBodyTraced][query-body], QueryTerms ([Values/Scalar][query-terms-values-scalar], [Resolution/Select][query-terms-resolution-select]) and the
[supported subset](../semantic-subset.md). Rule coverage must retain those branches;
it does not add SQL syntax or turn an unsupported observation into successful rows.

[query-form-shared-resolved]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Forms/QueryForm.lean
[query-form-queries-evaluation]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Forms/QueryTests.lean
[expr-form]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Forms/ResolvedExprForm.lean
[table-laws]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/FirstTableSourceLaws.lean
[joined-source]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/JoinedSourceLaws.lean
[join-laws]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/QueryJoinLaws.lean
[join-rules]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/SelectJoinRulesLaws.lean
[subquery-rules]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/StatementSubqueryLaws.lean
[calm-rule]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/SelectCalmRuleLaws.lean
[calm-execution]: ../../packages/belay/Belay/Sqlite/Tooling/Counterexamples/SelectCalmExecution.lean
[context-execution]: ../../packages/belay/Belay/Sqlite/Tooling/Counterexamples/SelectContextExecution.lean
[model-connection]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/ConnectionStep.lean
[compound-rules]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/SelectCompoundRulesLaws.lean
[derived-rules]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/DerivedSourceLaws.lean
[source-rules]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/PragmaAndEachSourceLaws.lean
[compound-ready-queries-evaluation]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/SelectCompoundReadyLaws.lean
[compound-ready-programs-statementrunlaws]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/SelectCompoundReadyLaws.lean
[compound-membership]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/SelectCompoundMembershipLaws.lean
[overflow-rule]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/SelectOverflowRuleLaws.lean
[overflow-execution]: ../../packages/belay/Belay/Sqlite/Programs/Claims/SelectOverflow.lean
[expr-laws]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Expressions/ExprEvalLaws.lean
[context-laws]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Expressions/ExprContextLaws.lean
[query-laws]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/QueryLaws.lean
[group-laws]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/GroupsPairwiseLaws.lean
[group-row]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/GroupRow.lean
[ungrouped-rules]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/UngroupedQueryRulesLaws.lean
[except-laws]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/ExceptCombineLaws.lean
[window]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/QueryWindowLaws.lean
[window-rules]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/SelectWindowRulesLaws.lean
[possible-laws]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/PossibleResultsLaws.lean
[output-laws-programs-claims]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Claims/OutputResultsLaws.lean
[output-laws-tooling-counterexamples]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Claims/CounterexampleOutputResultsLaws.lean
[output-facts]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Claims/QueryOutputFactsLaws.lean
[read-rule]: ../../packages/belay/Belay/Sqlite/Programs/Claims/ReadStepRule.lean
[bag-sample]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/Sample.lean
[query-eval]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/QueryEval.lean
[query-results]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/QueryResults.lean
[query-run]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/QueryRun.lean
[joins]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/QueryJoins.lean
[compound-rows]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/CompoundRows.lean
[subqueries]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/Subqueries.lean
[subquery-context]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/SubqueryContext.lean
[compound-run]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/CompoundRun.lean
[output-cases]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Claims/QueryOutputCasesLaws.lean
[row-order]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Values/Core/RowOrder.lean
[possible-results]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/PossibleResults.lean
[possible-on]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/PossibleOn.lean
[choices]: ../../packages/belay/Belay/Sqlite/Programs/Claims/ExecutionBranches.lean
[run]: ../../packages/belay/Belay/Sqlite/Programs/Scripts/ProgramRun.lean
[query-body]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Resolution/Select/QueryBodyTraced.lean
[query-terms-values-scalar]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Values/Scalar/QueryTerms.lean
[query-terms-resolution-select]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Resolution/Select/QueryTerms.lean
[database-lookup]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Catalog/StoredPositionLaws.lean
[two-sources]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/TwoTableSourceLaws.lean
[derived-window]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/SelectDerivedRulesLaws.lean
[subquery-results]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/SelectSubqueryRulesLaws.lean
[group-row-laws]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/GroupRowLaws.lean
[nested-dispatch]: ../../packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Eval/NestedDispatch.lean
