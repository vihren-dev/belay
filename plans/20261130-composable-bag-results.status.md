# Status: query meaning composed over bags

Created 2026-11-30.
Task: [20261130-composable-bag-results.task.md](20261130-composable-bag-results.task.md).
Specification: [ADR 0035](../docs/adr/adr-0035-composable-bag-results.md). Status: OPEN. Slice 2 is
complete, and its two pull requests are open: the model work on top of pull request 503, and the
judge change (corpus 59, its claims and the lock) on top of the model work. This layout has two
deviations: D10 and the task file name the judge change as the first pull request, and the task
file puts the authored cases in it, but the authored cases are in the model work. The owner
approved this layout on 2026-12-08 as an exception to D10 for slices 2, 3 and 4, and accepted
the second amendment of D9 (2026-12-04) with its effect on group S02: compiled code tests
query claims with three-valued tests that are exact on listed outputs, and has no
`Decidable` instance. The owner decided on
2026-12-02 to stop after slice 2, and on 2026-12-05 to continue with slices 3 and 4. Slice 3
and both stages of slice 4 are complete in pull requests 532 (model) and 533 (judge) on top of
pull request 525. The second stage has the Complete theorem and a listing of the alternatives
that is exact where the lister returns a list and is bounded by a work budget. The owner accepted
on 2026-12-08, as a record of the code, the amendment of D11 of 2026-12-07 (the two stages
and the bound of the listing) and the amendment of 2026-12-08. On the same day the owner
accepted for now the lost right outputs (issues 530 and 531 and the fix of issue 494), chose
option (b) of issue 538, and kept the refusal of D6 for a mixed ending. The owner also decided
on 2026-12-08 that slice 5 does not start now. Outstanding: the work of issues 536, 538,
542 (the `sum(1)` case) and 545, and the owner's reading of the pilot of proposal 1 of
issue 544 (done, local change `mounqqtw`, report `experiments/one-evaluator-pilot/REPORT.md`,
not pushed).

Relevant sources: `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/` (the bag module),
`packages/belay-sqlite-model/Belay/Sqlite/Model/Certificates/` (new in slice 1),
`packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Evaluation/`,
`packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/Output.lean`,
`tests/model_bag_imports_test.py`, `experiments/realizable-results/README.md`,
`experiments/membership-check/`.

## Progress

- 2026-11-30: the owner accepted ADR 0035. Two outcomes differ from the recommended options:
  the line guesses are no limit and do not stop the work (decision 6), and the capability score
  does not gate the ADR, with the losses of D13 accepted (decision 13, option (d)). Task and
  status files.
- 2026-11-30: slice 1, bag module (D3). New files `Bags/Traverse.lean` (`Bag.flatMap`,
  `Bag.traverse`), `Bags/GroupBy.lean` and `Bags/GroupByLaws.lean` (`Bag.groupBy`),
  `Bags/NDOrder.lean` (`ND.Certain`, inclusion with `bind_mono`, `bind_of_apply`) and
  `Bags/ChoiceSamples.lean` (the samples of the choice steps); examples in `BagExamples.lean`.
  No `Bag.pick` and no emptiness: no proof of the slice needs them. Tests: `just dev-build`,
  `python3 -m pytest tests/model_bag_imports_test.py tests/model_bag_axioms_test.py
  tests/test_model_package.py -k "not installed"`.
- 2026-11-30: refactor: findings of the review of 0ce352e6. Proof sketches for the bag lemmas
  that other proofs use, plain words for the order laws of `ND` and for `firstOfEach` and
  `distinct_sample`, docstring lines at most 100 characters, and the `groupBy` argument recorded
  as a proposed deviation. Tests: `just dev-build`.
- 2026-11-30: refactor: findings of the review of ff15a74c. The coverage property of
  `firstOfEach_isPick` in the order of `IsPick`, a proof sketch for `traverse_sample`, and a
  heading for the proposed deviation. Tests: `just dev-build`.
- 2026-11-30: slice 1, generic module `Certificates/` (D7, D8). The interface `Step` with its law
  `Step.Lawful` (`Step.lean`), the certainty test (`Certainty.lean`), the four combinators with
  their laws: `Step.chain` (`Chain.lean`), `Step.each` (`Each.lean`), `Step.pair` and its fold
  `Step.all` (`Pair.lean`), `Step.once` (`Once.lean`); Level 1 `Step.checkWith` (`Check.lean`),
  the bounded search (`Search.lean`), finders (`Finder.lean`) and their composition
  (`FinderCombinators.lean`); examples in `CertificateExamples.lean`, `CheckExamples.lean` and
  `FinderExamples.lean`. New test `tests/model_certificate_imports_test.py` (also: no file of laws
  imports a finder), with the helpers of `tests/model_bag_imports_test.py`; the axiom test names
  the main certificate theorems. Tests: `just dev-build`, `lake build` of the three example
  modules, `python3 -m pytest tests/model_bag_imports_test.py
  tests/model_certificate_imports_test.py tests/model_bag_axioms_test.py
  tests/test_model_package.py -k "not installed"`, and `python3 -m pytest -m "not mutants"
  tests/test_test_ownership.py tests/test_nix_test_targets.py tests/test_ci_scope.py
  tests/test_recipe_limits.py` for the new entry in `tests/nix_suites.json`.
- 2026-11-30: refactor: findings of the review of 300626fe. Kernel examples for `Finder.all` and
  `Finder.once` (new `FinderOnceExamples.lean`, a block whose choices depend on the chosen
  arrangement), the decoder of the examples reads at most one digit for each input row, the
  import test finds finder files in subdirectories, proof notes for the lawful toy steps,
  checked references, and the two kinds of failure of D1 in this file. Tests: `just dev-build`,
  `lake build` of the example modules, `python3 -m pytest tests/model_bag_imports_test.py
  tests/model_certificate_imports_test.py tests/model_bag_axioms_test.py`.
- 2026-11-30: refactor: findings of the review of b5fef12e. Plain words of the law of the prefix
  example, a decoder example with 21 rows, and in this file: a source with zero rows gives a
  present run whose flags are checked, and the handling of "no run" is open, with a second law of
  a step as a proposed deviation. Tests: `just dev-build`, `lake build` of the example modules.
- 2026-11-30: refactor: findings of the review of 7f795422. The conflict of "no run" with the
  exact law is stated for a valid choice whose meaning excludes `shown none`, and the
  query-level option names the theorems, the Level 1 check and the readiness check. No code
  change.
- 2026-11-30: slice 1 end. `just dev-build`, `just test-full` (78 passed) and `just verdict`
  (exit 0, no corpus gives `DISAGREE`) ran on the last commit of the slice.
  The milestone record is in the
  [simplification goal](../docs/development/lean-simplification-goal.md): 984 more code lines
  in the packages, no change of a capability group.
- 2026-11-30: slice 2 starts. A survey of the evaluator gave corrections of ADR 0035, made in
  the commit before this one and its refactor: `Bag.filterMap` in D3; the test of DISTINCT compares
  records (D5); the readiness check is one definition for `runStatement`, `Resolved.Query.described`
  and `Connection.SelectReady` (D6); the laws of a failing query step get the premise of the
  readiness check (D9). The decision on "no run" is in "How a failing step fits". The work of the
  slice runs in parallel jj workspaces, one for each coder: the generic additions to `Bags/` and
  `Certificates/`; the certificate arguments of the list evaluator; `Output.permitted` with the
  program rule (p2); the exact `sum` proof and the join laws. Their commits come back to this line
  by rebase.
- 2026-11-30: slice 2, generic additions, in this line by rebase. `Bag.filterMap`
  (`Bags/FilterMap.lean`); `Ranked.windowLists` with `Ranked.window_iff` (`Bags/WindowLists.lean`);
  in `Certificates/`: `Step.arrange` with its law and `CertaintyTest.arrange` (`Arrange.lean`),
  `Step.window` with `lawful_window` and the sample lemma (`WindowStep.lean`), `Step.transport`
  with `TransportCovers` and `lawful_transport_iff` (`Transport.lean`), `Step.through` and
  `Step.mapOut` (`Through.lean`), and the certainty tests of a chain and of parts
  (`CertaintyChain.lean`, `CertaintyParts.lean`). The choice of the window step is one
  arrangement for each tie group. Tests: `just dev-build`, the import and axiom tests of the bag
  and certificate modules.
- 2026-11-30: slice 2, exact `sum` test and source steps, in this line by rebase.
  `Queries/Evaluation/RunningSumRange.lean`, `RunningSumOrders.lean`, `RunningSumExit.lean`,
  `SumOrderFolds.lean`, `SumOrderTest.lean`: `sumOrderTest` says if no order, some orders or each
  order of the integer inputs leaves the signed 64-bit range, with the law
  `sumOrderTest_describes` (premise: each weight is in the range, which `Value.sumWeight_inRange`
  shows for the model's values) and `Resolved.Aggregate.sum_fails_describes`. An input of the
  REAL class gives no test result: such a sum does not fail. `Queries/Steps/JoinBags.lean`,
  `SourceBags.lean`, `SourceSteps.lean`: the rows of a join as a bag (`joinRowsBag`,
  `joinRows_perm`), and the steps `joinStep`, `fromStep` and `whereStep`, each a function of the
  bag (`Step.det`). `fromStep_lawful` holds for a FROM clause without a derived source; a derived
  source is a later commit of the slice. Tests: `just dev-build` on the joined line, the kernel
  examples `SumOrderExamples.lean` and `SourceStepExamples.lean`.
- 2026-11-30: slice 2, certificate arguments of the list evaluator for one block without a
  subquery, in this line by rebase. New files in `Queries/Evaluation/`: `BlockCertificate.lean`
  (`CallChoice`, `GroupCertificate`, `BlockCertificate`, `arrangeTies`),
  `BlockCertificateValid.lean` (the Boolean check), `BlockCertificateValidity.lean` (the
  proposition `BlockCertificate.Valid`, `valid_iff`, `valid_default`) and
  `BlockCertificateExamples.lean`. `Aggregate.eval`, `Aggregate.fails`, `Query.groupRecord`,
  `Query.keepsGroup`, `records`, `Query.uniqueRecords`, `Query.results`, `Query.fails` and
  `Query.run` take the certificate as an argument with the default `{}`. Decisions that the ADR
  does not fix: each choice is an entry of an association list with a default, so the default
  certificate gives the present rows by reduction; the key of a group is the list of its rows
  as `queryGroups` gives it; the choice of P1 is a list of arrangements, each for the tie group
  of which it is a permutation; `Valid` requires that each key names a group, call, column or
  term that can read the entry, but not that the run reads it; a compound query permits no
  group entry and no DISTINCT arrangement. `Aggregate.eval` is still one `match`; the call of
  one definition for each arm (D8) comes with the aggregate steps. Tests: `just dev-build` on
  the joined line, the kernel examples of `BlockCertificateExamples.lean`,
  `python3 -m pytest tests/test_model_package.py -k "not installed"`, and `just dev-verdict`
  before and after the change with equal prediction files.
- 2026-12-01: slice 2, steps of the aggregate calls, of a group, of the records and of the
  order tail, in this line by rebase. Files: `Queries/Steps/` (`ExtremumStep`,
  `ExtremumClassLaws`, `AggregateSteps`, `CallSteps`, `CallStepExtrema`, `CallStepTests`,
  `RowReader`, `KeyedEntries`, `AllStepLists`, `GroupBlock`, `GroupBlockLaws`, `GroupStep`,
  `GroupStepRun`, `GroupStepValid`, `GroupStepCovers`, `GroupStepLaws`, `GroupingStep`,
  `RecordsStep`, `RecordsStepValid`, `OrderSteps`, `OrderStepAgreement`,
  `OrderStepCompleteness` and their example files), `Certificates/` (`SameResults`,
  `DistinctStep`, `WindowCertainty`, `RankWindowStep`, `OrderTail`) and `Bags/`
  (`TieGroupsApart`, `ArrangeGroups`). Main statements: `callStep_lawful`,
  `groupRecordStep_lawful`, `recordsStep_lawful`, `recordsStep_run`, `recordsStep_permits`,
  `recordsStep_sample`, `Query.orderTail_lawful`, `Query.results_eq_orderTail`,
  `Query.results_default_eq_sample` and `Query.exists_valid_of_orderTail_valid`.
  Decisions that the ADR does not fix:
  - The step of a call and the step of a group take the choice type of the certificate
    (`CallChoice`, `GroupCertificate`), with the check and the run of the evaluator. Their
    meaning is the meaning of a step that the combinators compose. `Step.SameResults` links the
    two: each valid choice of one step shows a result of a valid choice of the other. So the law
    and each certainty test carry over.
  - Difference from the letter of D8: the arms of `Aggregate.eval` do not call the definitions of
    the step files. The run of the step of a call is the evaluator, by definition
    (`callStep_stepWith`). The direction is step to evaluator, not evaluator to step. One
    definition still gives the value. The ADR text gets this correction with the next change of
    the ADR.
  - Equal calls of a query share one choice: the group step chooses once for each call of
    `query.groupCalls`, which is the list of the calls without repetitions.
  - A reader of a row (result column, ORDER BY term, HAVING) chooses its row without regard to a
    `min` or `max` call beside it, as D4 says for readers. The resolver refuses a bare column,
    so this choice reaches only the readers that the resolver passes.
  - The choice of the order tail is the pair of the DISTINCT arrangement and the list of the tie
    arrangements of the certificate. Each list of tie arrangements is a valid choice.
  - `Step.classesSingle` is the certainty test of DISTINCT over whole records, for the listing
    work.
  Not done by these steps: the direction from a valid choice of the records step to a block
  certificate (the order tail has it), compound queries and subqueries.
  Tests: `just dev-build` on the joined line, the kernel examples of the example files, and
  `python3 -m pytest tests/model_bag_axioms_test.py tests/model_bag_imports_test.py
  tests/model_certificate_imports_test.py`.
- 2026-12-01: slice 2, the step of one block with its meaning and the theorems of D1. Files in
  `Queries/Steps/`: `BlockStep` (`Query.blockStep`, the chain of `whereStep`, `recordsStep` and
  `Query.orderTail`; `Query.blockStep_lawful`; `Query.blockTest`), `BlockChoice`
  (`queryGroups_nodup`, `BlockCertificate.ofBlockChoice_valid`), `BlockMeaning`
  (`Query.rankedResults`, `Query.rankedRun`, `Query.meaningOn`, soundness, completeness and the
  sample over source rows), `BlockLaws` (`Query.meaning`, `BlockCertificate.ValidIn`,
  `Query.certificateFails`, `Query.rankedRunIn`, `Query.sound`, `Query.complete`,
  `Query.sample`) and `BlockStepExamples`. Decisions that the ADR does not fix:
  - The meaning over a database folds `QuerySource.joinBag` over the sources and does not read
    `Query.source`. `Query.meaning_iff` links it to the source rows for a query without a
    derived source. `fromStep` is not a part of the chain, because it gives optional source
    rows with a fault and the block step reads a bag of rows.
  - `Query.meaningOn` binds the window as `Query.run` does. Without a bound window the meaning
    permits no result.
  - `run c` of D1 is `Query.rankedResults`, a definition over the functions of the evaluator.
    `fails c` of D1 is `Query.certificateFails`; the name `Query.fails` is the overflow
    predicate.
  - Completeness over source rows gives a certificate whose ranked result is equal to the
    result, with no premise about failures. The form of D1 adds the premise only for the one
    certificate that the proof builds.
  - The sample theorem has the premise that the default certificate does not fail, which is
    weaker than the premise of D1.
  - `queryGroups` gives no two equal lists of rows, so a certificate with one entry for each
    group reads each entry back.
  - `Step.validEach_iff` is a general lemma in `BlockChoice.lean`; it can move to
    `Certificates/Each.lean`.
  Tests: `just dev-build`, the kernel examples of `BlockStepExamples.lean`, and
  `python3 -m pytest tests/model_bag_axioms_test.py tests/model_bag_imports_test.py
  tests/model_certificate_imports_test.py`.
- 2026-12-01: slice 2, the output form `Output.permitted` (D9) and rule (p2). The commits
  come from a parallel workspace and are now in the main line.
  - `runScriptPermits` is the predicate of the results that a step permits besides its raw
    output. `OutputChoice` takes the predicate as an argument, and `Sql.Branch` gives it
    `runScriptPermits`.
  - At this revision `runScriptPermits` holds for each canonical result of a step whose output
    is `.permitted`. This is a sound over-approximation. No statement produces `.permitted`
    yet. The commit that produces it narrows the predicate to the results of the meaning.
  - Decision on the decisions of programs: they keep their `Decidable` instances, which are
    classical only at `.permitted` (`PermittedResults.decideClassically`). So each existing
    proof by `decide` still closes. The compiled checks `Sql.checkWithoutPermitted` and
    `Sql.succeedsFromWithoutPermitted` have the law `= true ↔ claim ∧ Sql.ListsOutputsFrom`.
    The screen of `#sql_check` uses them through `Check.SufficientTest`. The ADR text of D9
    has this form now; it said "a Boolean check with a law" before.
  - Laws with a new premise: `sendStatements_single_observations` and
    `translatesAt_of_outputs` (the two steps permit the same results); `mem_selectedValues`
    and `sendReached_single` (the output is not `.permitted`). The list of changed claims at
    the end of the slice includes them. `Sql.branch_index_iff` keeps its statement.
  - Open: the producer of `.permitted`, a general proof of `Sql.ListsOutputsFrom`, and a
    screen for a negated claim about a program.
  - The ADR text of D8 now gives the direction that the code has: the run of the step of a
    call is the evaluator by definition.
  Tests: `just dev-build`, `python3 -m pytest tests/model_bag_axioms_test.py
  tests/model_bag_imports_test.py tests/model_certificate_imports_test.py
  tests/surface_check_screen_test.py tests/surface_execution_test.py
  tests/surface_migration_patterns_test.py tests/surface_s6_foundations_test.py`.

- 2026-12-01: slice 2, the Level 1 check of a block, the decoders and the finders (D7, D8).
  The commits come from a parallel workspace and are now in the main line.
  - `Query.checkOn` (over source rows) and `Query.check` (over a database) check a block
    certificate against a ranked result, with soundness and completeness
    (`Query.checkOn_sound`, `Query.checkOn_complete`, `Query.check_sound`,
    `Query.check_complete`). The premises of the check over a database are `simple` and
    `plain`.
  - Decision: the two check steps (`Query.checkStepOn`, `Query.checkStep`) carry no
    `Step.Lawful` instance. Their laws are the four theorems above.
  - `Query.complete` is more general: its premise `noneFails` is needed only for the
    certificates that give the result in question.
  - The decoders and the finders are in `Queries/Steps/Finders/`. They have no law. A new
    test, `tests/model_finder_imports_test.py`, checks that no file of laws imports them. The
    test reads the imports with the pinned compiler (`lean --deps-json`) from the sources of
    the checkout. The root module and example files are exempt.
  - Limits of the finders: a proposal permutes at most one tie group. A candidate with an
    arrangement before `DISTINCT` cannot pass while the DISTINCT test of the evaluator is false
    for the query. Compiled code builds the full proposal list before the search reads it, so
    its cost grows with the factorial of the number of rows. Compiled runs of the finders and
    `ToExpr` for certificates are not done.
  - The coder stopped at the rule "four review rounds in a row with new must findings". Each
    open finding was about a tokenizer of Lean headers that the import test had. The
    integrator replaced the tokenizer by the compiler call; the review of that change had two
    must findings, and the review of their fix had none.
  Tests: `just dev-build` (before the lakefile entry of the five new core modules; after it,
  `lake build` of the model package), `python3 -m pytest tests/model_finder_imports_test.py
  tests/test_model_package.py` without `test_installed_core_and_codec_consumer`,
  `tests/model_bag_axioms_test.py`.

- 2026-12-01: slice 2, listable blocks, the listing law and the DISTINCT test over whole
  records (D4, D9). The commits come from a parallel workspace and are now in the main line.
  - `Query.listableOn` (over source rows) and `Query.listable` (over a database) say whether
    the evaluator can list the possible results. They can be true when the window cuts a
    tie group with records that are not equal, where the test of the whole block
    (`Query.blockTest`) is false. The listing
    law `Query.mem_possibleResults_iff_meaning` says that, for a listable block, the bound
    query lists `r` exactly when the query permits some `p` with `p.canon = r`. Its
    premises: `simple`, `plain`, the source is found, the window binds, and the block is
    listable.
  - `Query.distinctRecordsCertain` replaces `Query.distinctCertain` in the evaluator and in
    each law that named it. The premise of these laws is stronger only when records with
    equal output rows have different sort values. `Query.listableOn_eq` connects the test
    with `Query.listableOn`.
  - Open, from the owner's interim review of 2026-12-01: the test of a `sum`, `avg` or
    `total` call is true only when all operand values are equal, so a block with an integer
    `sum` over different values is not listable. D4 requires the exact test
    (`sumOrderTest`) there. This must be repaired before a statement produces `.permitted`.
  - Open: `tests/surface_select_rules_test.py::test_extremum_and_null_cases` fails
    (`null_customers` in `tests/surface/Queries/Tests/SelectNullAggregateCases.lean`, the
    proof of `safe`). The cause is not yet found.
  Tests: `just dev-build`, `python3 -m pytest tests/model_bag_axioms_test.py
  tests/model_finder_imports_test.py tests/model_certificate_imports_test.py
  tests/model_bag_imports_test.py tests/test_model_package.py
  tests/surface_select_rules_test.py tests/surface_select_sources_test.py` without
  `test_installed_core_and_codec_consumer`; the comparison of the predictions of
  `predict-all.sh` before and after the change of the DISTINCT test.
- 2026-12-01: slice 2, the rules of `sql_select` as laws of the meaning (D9). The commits
  come from a parallel workspace and are now in the main line.
  - `Query.exists_sorted_of_meaningOn` is the order law over the meaning: for a block that
    is not compound, each list of a permitted result is the window of `bound` over a sorted
    permutation of the records of some valid certificate. The order and window rules
    (`Query.exists_sorted_perm_of_meaningOn`, `Query.length_of_meaningOn`,
    `Query.perm_of_meaningOn`, `Query.exists_sorted_of_meaningOn_window`,
    `Query.card_toBag_of_meaningOn`) come from it or from the law of the block step.
  - The projection rules (`Query.perm_of_meaningOn_plain`, `Query.mem_meaningOn_plain`) and
    the rules of an aggregate query without `GROUP BY` (`Query.mem_meaningOn_ungrouped`,
    `Query.arrange_meaningOn_ungrouped`) are in `MeaningRowRules.lean` and
    `MeaningAggregateRules.lean`.
  - The conclusions name some valid certificate, not the default certificate: for a block
    that is not listable, a permitted result can come from another certificate.
    `MeaningRuleExamples.lean` has such blocks (`DISTINCT` with `NOCASE`, `group_concat`
    with `ORDER BY`).
  - The rules over `Query.possibleResults` keep their statements and proofs.
  - The laws are registered in `SqlSelectRules.lean`.
  - Open: `phasesOfFact` gives a `Query.meaningOn` fact only the filter and expression
    phases, so `sql_select` uses the new rules only through hints. The arm and a surface
    test of `sql_select` without hints are the next commit (review findings
    `20261201T081416Z-382530e7#1` and `#2` are deferred to it).
  Tests: `just dev-build`, `python3 -m pytest tests/model_bag_axioms_test.py`,
  `python3 -m pytest tests/test_model_package.py -k root_imports`.
- 2026-12-01: slice 2, repair of the certainty tests of the calls, after the owner's interim
  review. The commits come from a parallel workspace and are now in the main line. This entry
  closes the two open points of the entry before the rules of `sql_select`.
  - `sumOrderTest` now checks the signed 64-bit range of each weight. An input of the REAL
    class gives `some .never`, because such a sum does not fail. Integer-class inputs with a
    weight outside the range give `none`. `sumOrderTest_describes`,
    `sumOrderTest_eq_some_iff` and `Resolved.Aggregate.sum_fails_describes` lose the premise
    `inRange`. `Value.sumWeight_inRange` is removed, and `sumOrderTest_eq_none` is now
    `sumOf_no_overflow_of_double`. This replaces the description in the entry of 2026-11-30.
  - `callTest` of `sum`, `avg` and `total` is true when the operand values that are not NULL
    are all equal, or when the exact test is true: `sumValueCertain` for `sum` (no order
    leaves the range, or each order does and the value is NULL) and `sumStateCertain` for
    `avg` and `total` (integer-class inputs and no order leaves the range). The failure of
    `sum` is not part of the test: `Aggregate.fails` reports it. With a REAL among different
    values the tests are false, because the model has no law for the order of REAL addition.
  - The tests of `group_concat` and `json_group_object` skip the rows that the call skips
    (a NULL operand, a NULL label). `json_group_array` reads each row.
  - `CertaintyTest.or` and `CertaintyTest.arrangedWhen` are new and generic.
    `CertaintyTest.arrangedBy` takes a key of type `Option K`.
  - The surface test `test_extremum_and_null_cases` failed because `Query.fails` passes the
    choice of the certificate to `Aggregate.fails`. The proof in the test now rewrites the
    default choice. No law of the library changed for it.
  - The docstrings of the group steps name the right `Option` types.
  - Review finding `20261201T082304Z-9a94c422#4` (size of `Model.lean`) is rejected there; the
    split of the root module into sub-roots is the next repair.
  Tests: `just dev-build`, `just dev-verdict` before and after the change,
  `python3 -m pytest tests/model_bag_axioms_test.py tests/test_model_package.py
  tests/surface_select_rules_test.py` without `test_installed_core_and_codec_consumer`;
  the kernel examples in `BlockListingExamples.lean` and `SumOrderExamples.lean`.
- 2026-12-01: slice 2, `sql_select` without hints on the meaning of a block. The commits come
  from a parallel workspace and are now in the main line. This entry closes the open point
  of the entry about the rules of `sql_select`.
  - `phasesOfFact` gives a `Query.meaningOn` hypothesis the result phases (`resultPhases`),
    as it does for a member of `Query.possibleResults`. A hypothesis of `Query.meaning` over
    a database gets no result phase: rewrite it with `Query.meaning_iff` first.
  - `ruleFact` names the key that stops a second application of a rule: the collection for
    a membership, the type otherwise. Two permitted results of one block are two facts.
  - `Query.mem_meaningOn_ungrouped` is not a registered rule. It gives an equation for the
    result, and its substitution changes the `meaningOn` hypothesis, so that each rule
    applies again. It works as a hint. `Query.arrange_meaningOn_ungrouped` is registered.
  - The coder stopped at the rule "four review rounds in a row with new must findings". Each
    round was about a replacement of `substVars` that kept the result as a variable. The
    integrator deleted the replacement and unregistered the rule above; the next review had
    two must findings (one fixed by a test of the hint, one rejected with a reason), and
    the review after it had none.
  Tests: `just dev-build`, `python3 -m pytest tests/surface_select_rules_test.py`
  (`test_meaning_rules` runs `tests/surface/Queries/Tests/SelectMeaningCases.lean`).
- 2026-12-01: slice 2, repair of the finders and of the roots of the model (interim review of
  the owner, findings 3, 4 and 5). The commits come from a parallel workspace and are now in
  the main line.
  - The finders have their own root, `Belay.Sqlite.Model.Finders`, which the root of the
    model does not import. The root of the model imports the sub-roots `Model/Bags.lean`,
    `Model/Certificates.lean` and `Model/Queries/Steps.lean`.
  - `Finder.decode` and `Finder.candidates` give lazy lists (`Proposals`). A search builds
    them only as far as it reads them; `Proposals.search_toList` states that the lazy search
    is the search of the list.
  - The decoder of a group reads each result row in turn (`Query.decodedColumns`), and a
    decoded column can get its default choice back (`Query.readerEdits`).
  - The finders arrange only the tie groups that the window cuts (`windowCuts`,
    `cutTieCandidates`), and decode the cut that the result rows show (`decodedCutTies`).
  - `TextLayout.arrangeRows` tries one row of each piece and separator
    (`TextLayout.distinctRows`). `Aggregate.decodeArrangement` reads the JSONB group
    aggregates.
  - `tests/model_finder_imports_test.py` is in the model suite of `tests/nix_suites.json`. It
    uses `runtime_root`, follows imports transitively, has no exemption for a root, and reads
    the two prefixes of finder modules. The owner asked for `runtime_root`; an earlier review
    finding asked for the opposite, and the request of the owner applies.
  - The axiom audit (`tests/model_bag_axioms_test.py`) imports the two roots, because it
    names `Finder.search_found`.
  - Open points: `tools/public_doc_inventory.py --entry Belay.Sqlite.Model` does not reach the
    finder modules; the cost of `decodedCutTies` grows with the records times the shown rows;
    the permutations before `DISTINCT` are lazy, but their number is a factorial.
  Tests: `just dev-build`, `python3 -m pytest tests/test_model_package.py
  tests/model_finder_imports_test.py tests/model_certificate_imports_test.py
  tests/model_bag_imports_test.py tests/model_bag_axioms_test.py tests/test_test_ownership.py
  tests/test_nix_test_targets.py tests/test_ci_scope.py tests/surface_layers_test.py`.
- 2026-12-01: slice 2, the readiness check and the producer of `Output.permitted` (D6, D9).
  The commits come from a parallel workspace and are now in the main line.
  - `Resolved.Query.readiness` (`readinessWith`, `readinessOn`) has three answers: no valid
    certificate fails, each fails with one error, or refused. `runStatement` and
    `Query.described` call it through `Query.readyWith`; `Connection.SelectReady` has a field
    for its answer. Laws: `Query.certificateFails_of_noneFails`,
    `Query.certificateFails_of_fails`, `Query.fails_of_overflowOutcome`,
    `queryEffect_eq_error`.
  - The check refuses a `SUM` whose overflow depends on the arrangement, in each output
    shape. A query without source rows passes, as before.
  - `Resolved.Query.permittedOn` gives the sample of a covered query (no subquery, not
    compound, no derived source) that is ready and not listable; `Output.ofStep` then gives
    `Output.permitted`. `permittedOn_sound` states that the meaning permits the sample.
  - `runScriptPermits` holds only at an output `.permitted`, and there it is
    `Resolved.Statement.MeaningPermits`: the result is the canonical form of a result that
    the meaning permits. Laws: `runScriptPermits_of_output`, `runScriptPermits_of_check`
    (a Level 1 certificate), `not_runScriptPermits_of_listed`.
  - Changed claims. The bridge laws of a `SELECT` step take the premise that
    `permittedOn` gives none, or that the output is not `.permitted`; the overflow premises
    name `Query.overflowOutcome`; the fault premises name `readinessWith`. The slice end
    lists each claim with its old and new statement.
  - `NoWrites` now excludes each aggregate query. This is wider than the readiness check
    needs; the next part narrows it.
  - Kernel examples: `Programs/Scripts/ReadinessExamples.lean`.
  - The comparison of `just dev-verdict` before and after shows no changed prediction.
  - Review findings rejected: the kernel proof that a `group_concat` step does not permit
    `'a,a'` (the examples of D12 give it over the meaning, in the next part); the catch-all
    arms in the extraction of an example. Deferred: `docs/semantic-subset.md`.
  - Open points: the surface tests that use the changed laws do not compile yet (next
    part); `Query.listableOn` does not read the window, so a `LIMIT 0` over a `SUM` whose
    overflow depends on the order gives `.permitted` of the empty result.
  Tests: `just dev-build`, `python3 -m pytest tests/test_model_package.py
  tests/model_bag_axioms_test.py tests/surface_layers_test.py`.

- Slice 2, the clients of the permitted output (stopped before its end; local, not pushed).
  - Model: `Query.sumFree` with `Query.overflowOutcome_of_sumFree`
    (`Schema/Dispatch/SumFreeOverflow.lean`); `Query.listableOn_of_ungrouped` and
    `Query.permittedOn_of_listableOn` (`Schema/Dispatch/PermittedListable.lean`);
    `runScriptPermits_query_iff` (`Programs/Scripts/PermittedMeaning.lean`). `NoWrites` now
    excludes only a query with `SUM`.
  - Package `belay`: `Sql.check_query_permitted` (`Programs/Claims/PermittedReadRule.lean`),
    `sql_run` at a permitted read (`SqlRunPermitted.lean`), the tactic `sql_listed`, and the
    screen of `#sql_check` with an undecided result (`SufficientTest.listed`,
    `CheckUndecided.lean`).
  - The comparison of `just dev-verdict` before and after shows no changed prediction.
  - Stopped: some surface claims are false under the model, because a query that is not
    listable gives `.permitted` (grouped bare columns under `NOCASE`, `SUM` whose overflow
    depends on the order, `SUM` over REAL, extremum rows). Seven true claims have no restored
    proof. The fourth review round had two "must" findings on `packages/belay/README.md`
    (deferred to the next part). The surface tests `surface_select_rules_test`,
    `surface_select_procedure_test`, `surface_group_values_test`,
    `surface_expression_grouping_test` and one test of `surface_success_test` fail.
  - Owner review of 2026-12-01, seven findings. Three parts work on them in parallel:
    (E) an uncertain `SELECT DISTINCT` gives `.permitted` on the statement path and keeps its
    refusal on the write and nested paths, `LIMIT 0` is listable, the missing kernel examples
    of D12; (F) one bridge rule over the meaning for both output forms, a constrained output
    in its premise, `sql_run` after a permitted read, the restated claims; (G) the
    three-valued screen of `#sql_check`, the block finder with a bound window and lazy tie
    candidates, the inventory of the finder root. `docs/semantic-subset.md` follows part E.
  Tests: `just dev-build`, the `tests/surface_*_test.py` files except the tests named above.

- 2026-12-01, part G of the owner review (findings 2, 4, 6b, 7), in the main line:
  three-valued compiled tests for the screen of `#sql_check` (`TestOutcome`,
  `SufficientTest` with `holds_of_outcome` and `false_of_outcome`, instances for
  negation, conjunction, disjunction and implication; `screenPremise`); the block
  finder reads the bound window (`Query.boundWindow`) and makes the tie choices
  lazily (`Proposals.sublistsOfLength`, `cutTieCandidates`); the docstrings of
  `TieFinder.lean` name the type `α`; `tools/public_doc_inventory.py` reads the
  closures of `Belay.Sqlite.Model` and `Belay.Sqlite.Model.Finders`.
  Tests: `tests/surface_check_screen_test.py`,
  `tests/surface_permitted_results_test.py`, `tests/model_finder_imports_test.py`,
  `tests/model_bag_axioms_test.py`, `tests/test_public_doc_inventory.py`.
- 2026-12-01, after part G: the certificate of a counterexample
  (`CounterexampleWitness.lean`) falls back to the compiled test of the claim
  (`conclusionRefuted`, `premiseCertified`), so a false conjunction is refuted in
  each order of its parts; cases `conjunction-reversed` and `tested-premise` of
  `tests/surface_check_screen_test.py`. The default `BlockCertificate` instance has
  its docstring, which the inventory of the finder root requires.
  Open from part G: the README text about `#sql_check` must say that a
  certified outcome `TestOutcome.fails` of the test of one part refutes a
  conjunction, also when the test of the other part is undecided (after part F,
  which edits the README). Cost notes, no change planned:
  `decodedCutTies` costs records times shown rows; the arrangements before
  `DISTINCT` are lazy but factorial.

- 2026-12-02, part E of the owner review (findings 1 and 5, and the missing D12
  examples), in the main line: `Query.run` has no fault for an uncertain
  `SELECT DISTINCT`. A query statement gives `Output.permitted` when the query is
  covered (`Query.coveredWith`: no subquery, not compound, no derived source), its
  readiness check gives no failure and it is not listable (`Query.permittedOn`). A
  ready `SELECT DISTINCT` with a bound `LIMIT` of 0 is listable and gives no rows. The other
  readers keep the refusal through `Query.settledRun` and `Query.refusesDistinct`:
  `INSERT … SELECT`, subqueries (derived sources, CTEs, views, compound terms) and
  trigger steps. A bound `LIMIT` of 0 makes a block listable (`Query.windowEmpty`);
  ADR 0035 D9 now says so. New kernel examples: `DistinctReaderExamples.lean`
  (owner example, script level), `ChoiceMeaningExamples.lean` (GROUP BY under
  NOCASE, JSON and text in one group, `min` tie, HAVING certificate),
  `ReadinessExamples.lean` (three zero-limit cases).
  Laws that changed: the list is in the report of part E, and goes into the list of
  changed claims at the end of the slice.
  The runner predicts the sample for `Output.permitted` (D10). No corpus has a case
  whose only refusal was an uncertain DISTINCT of a covered query, so the authored
  cases of the judge pull request must add one.
  Tests: `tests/test_model_package.py`, `tests/model_bag_axioms_test.py`,
  `tests/model_finder_imports_test.py`, `tests/surface_layers_test.py`,
  `tests/surface_permitted_results_test.py`, `tests/surface_check_screen_test.py`,
  `tests/surface_select_sources_test.py`, `tests/surface_claims_test.py`.
  Open: part E removed the DISTINCT argument of `Run.query_returnsResult_calmTable`,
  `Run.query_overflow_calmTable` and `Run.query_returns_catalog_rows`; the surface
  fixtures of part F need the same edit.

- 2026-12-02, part C, the authored cases of slice 2, in the main line: corpus 59
  (`conformance/corpus-v59`, 25 cases, recorded from native SQLite by
  `conformance/permitted_result_evidence.py` from
  `conformance/authored_permitted_results.py`) with its claim in `judge/claims.json`.
  15 cases are in `mustAgree`: DISTINCT over rows that are equal and differ (NOCASE,
  RTRIM, two columns, ORDER BY, LIMIT, integer and real), the grouping column under
  NOCASE, `group_concat`, `string_agg`, `json_group_array`, `min` and `max` over ties,
  HAVING over such an aggregate, and a literal and a bound `LIMIT` of 0. 10 control
  cases record the boundary of the slice: the DISTINCT in `INSERT … SELECT`, a derived
  source, a common table, a view, a compound term, a trigger step and next to a
  subquery, and a bare column next to an aggregate, which ADR 0035 leaves refused.
  The trigger control is refused by the rule for the source of an `INSERT` in a
  trigger, before the DISTINCT check.
  These commits belong to the judge pull request. The judge lock is not made yet
  (`just judge-lock` when the pull request is assembled), so the lock check of Nix
  fails until then.
  Tests: `tests/conformance_permitted_results_test.py`,
  `tests/conformance_grouping_corpus_writers_test.py`, `tests/test_judge.py`,
  `tests/test_locked_corpora_inventory.py`, `tests/test_nix_test_targets.py`,
  `tests/test_test_ownership.py`.

- 2026-12-02, part F of the owner review (finding 3), in the main line: one bridge
  rule `Sql.check_query_meaning` for a ready read, with no premise about the form of
  the output; `Sql.check_query_permitted` is deleted. `Connection.readyRead_of_catalog`
  and `Script.outputOn_ready_catalog` (a ready read over a catalog does not fail and
  does not end the run, also with a permitted output); `sumOrderTest_never_of_between`.
  `sql_run` tries `sql_select` first, then the rows of a step with one result, and
  then turns the read into a goal over the meaning when the premises of the rule
  evaluate. The check for `sorry` in `closesChecked` is new. The README of package
  `belay` and `docs/semantic-subset.md` describe the choice of the row of a group and
  of the order of the rows that an aggregate reads.
  Surface claims that changed (old → new), for the list of the slice:
  - `customer_counts`, `large_counts`, `repeat_customers`, `min_amount`,
    `grouped_empty`, `empty_aggregates`, `null_customers`: `returnsLists` → a check
    over each list that the meaning permits.
  - `counts_witness`, `repeat_witness`, `deciding_row_contrast`: one output → the
    customer is `acme` or `ACME`. `deciding_row_witness` is new: the meaning permits
    `'acme'` next to the least amount of the other row (ADR 0035, D2: a deciding
    call does not narrow the choice of the row).
  - `null_having_contrast`: `returnsResult []` → a check of `.ok []`.
    `group_row_claim`: `[]` → `[]` or `[[2]]`. `joined_customers`: the scan order →
    a permutation of it.
  - `sumCents_results` → `sumCents_check` (premise `sumOrderTest = never`);
    `sumCents_overflow` (premise `sumOrderTest = always`); `sumCents_claims` →
    `sumCents_fails`. `cancelLedger`: `Fails` → one output `Output.unmodeled`,
    because only some orders overflow. `integer_cents`: the never premise and a check.
  - `bridge_instance`: each database → the databases with the catalog of the sample.
  - `max_row`, `last_call_decides`, `associated_column`, `first_row`
    (ClaimsGroupValues) and `numbers_of_a_term` (ClaimsExpressionGrouping):
    `Output.bag` or `Output.ranked` → `Output.permitted` with the sample.
  - `balance_of_bounds`: `Holds (balance a) db` → the query does not fail and no
    output ends the run. The bounds do not give `Holds`: a SUM over REAL cells
    depends on the order of the rows, so some ledgers that meet the bounds give a
    permitted output. `balance_ok` (`Succeeds`) still holds.
  Not changed, and now out of date: rows A07, A09 and A10 of
  `docs/records/select-automation-acceptance.md` (a record of an earlier state).
  Open: the closers of `sql_select` cover the listed and the overflow premises only.
  Tests: `tests/surface_success_test.py`, `tests/surface_permitted_results_test.py`,
  `tests/surface_group_values_test.py`, `tests/surface_expression_grouping_test.py`,
  `tests/surface_select_aggregate_test.py`, `tests/surface_select_rules_test.py`,
  `tests/surface_select_procedure_test.py`, `tests/surface_select_sources_test.py`,
  `tests/surface_claims_test.py`, `tests/surface_counterexample_test.py`,
  `tests/surface_check_screen_test.py`, `tests/surface_layers_test.py`,
  `tests/model_bag_axioms_test.py`, `tests/model_finder_imports_test.py`,
  `tests/test_model_package.py`, `tests/test_public_doc_inventory.py`,
  `tests/test_nix_test_targets.py`, `tests/test_test_ownership.py`.
- 2026-12-02, owner finding 6a, in the main line: the README of package `belay` and
  `docs/semantic-subset.md` describe the row of a group, the aggregates that read the rows in
  each order, and the output of a covered query for each readiness answer. Five review rounds;
  the owner decided on 2026-12-02 to correct the sentence a fifth time after the stop of the
  four-round rule. Tests: `tests/docs_test.py`, `tests/restriction_registry_test.py`.
- 2026-12-02, records of the end of slice 2: `docs/records/adr-0035-slice-2-changed-claims.md`
  lists each changed claim with its restatement (owner decision 13) and the evidence for the
  11 capability groups for which ADR 0035 D13 predicts a score of zero or the status unknown
  under rule (p2); for the other 19 groups the comparison of the statements found no changed
  claim, and no separate audit was made, so the milestone row records them as unknown. The
  milestone row of slice 2 is in
  `docs/development/lean-simplification-goal.md`. Open at the end of slice 2:
  - `just verdict` stops, because corpus 59 and the judge differ from
    `integrity/judge.lock.json`. The lock change belongs to the judge pull request.
  - The mutants `count_counts_null`, `having_keeps_null` and `aggregate_first_row` do not build:
    the import closure of the case classification now has laws of `Queries/Steps` about the
    code that the mutants change (through `Schema/Dispatch/PermittedOutput.lean`). The next
    change separates the definitions that the classification runs from these laws.
- 2026-12-02, the implementation of slice 2 is complete in the main line; the checks of the end
  of the slice are outstanding. Not yet recorded above:
  - Parts P and Q: the split of the definitions that the case classification runs from the
    laws of `Queries/Steps`, so that the mutants `count_counts_null`, `having_keeps_null` and
    `aggregate_first_row` build again, and the corrections after the external review.
  - Part T, test timing: the model ownership check compiles in parallel; the `packages` suite
    takes the Lean sources of the model as input; the installed-consumer test is in
    `tests/lean_packages_test.py`; the surface suites are `surfaceAssertions`,
    `surfaceSchemaChecks` and `surfaceAutomation`; each comparison mutant is its own test item.
    The proof change for `tests/surface/Schema/Tests/AddCustomerInstances.lean` from this part
    is not applied: the amendment of D9 changed that proof.
  - `Shared/Execution/RowOrder.lean`: the tie-break of `compareNormal` compares integers, and
    the proof uses no fact about the scale of integers, so the mutant `integer_as_double`
    builds. The same change is pull request 504 on `main`.
  - Amendment of D9 (accepted by the owner on 2026-12-02): a claim about a query at
    `Output.permitted` reads the meaning of the statement. `Output.returnsResult`,
    `Output.Permits` and `Output.Equivalent` take the predicate of the statement;
    `Run.permits` holds it for the first statement (`Sql.firstPermits`). Restored:
    `balance_of_bounds` with `Holds`, the SELECT result bridges without a premise on the
    catalog, the row-presence assertions of S07, the equivalence laws of outputs for a fixed
    meaning. Weaker: `AddCustomerSite`. Not restored: the aggregate claims (group counts,
    HAVING, extrema, NULL aggregates, the ledger instances); each needs a proof over each
    permitted row order. Lost: compiled code cannot decide a claim about a query; the kernel
    decides it on listed outputs. ADR 0035 D13 puts this loss in the essential group S02, which
    then scores zero. This loss needs an owner decision.
    Record: `docs/records/adr-0035-slice-2-changed-claims.md`.
  - The line is on the head of pull request 503 (slice 1).
  - Milestone row "End of ADR 0035 slice 2" in `docs/development/lean-simplification-goal.md`.
  - The owner decided on 2026-12-02: finish slice 2 and then stop. Slice 3 does not start.

- **Slice 3, done** (2026-12-05 and 2026-12-06, local commits, not pushed).
  - The owner decided on 2026-12-06 (ADR 0035, Owner decisions): the shape of the corpus 59
    query stays refused (issue 527), the condition of D6 for a failing derived source (issue
    528), the model pull request before the judge pull request, and the long-term goal that
    the sample is the result of SQLite (issue 526).
  - Done: the expansion of a query into its occurrences with one certificate for each
    (`NestedQuery.lean`, `NestedCertificate.lean`); the meaning of a compound operator over
    the permitted operand arrangements (`CompoundRelation.lean`, `CompoundFoldLaws.lean`); the
    meaning of a derived source over the rankings of its child (`DerivedSourceLaws.lean`); the
    nested run with the two rules of D6 (`Schema/Dispatch/NestedRun.lean`,
    `NestedDemand.lean`); the meaning of a linked query with soundness, completeness, the
    sample law and the Level 1 check (`NestedMeaning.lean`, `NestedRootLaws.lean`,
    `NestedCheckLaws.lean`). The database-level block laws now use the linked form;
    `BlockCheckIn.lean` and `BlockLaws.lean` are deleted.
  - Tests of the commits: `tests/surface_select_sources_test.py` (fixtures
    `NestedChoiceCases.lean` and `SelectDerivedCases.lean`),
    `tests/surface_permitted_results_test.py`, `tests/model_bag_axioms_test.py`,
    `tests/model_bag_imports_test.py`.
  - The dispatcher still uses the evaluator of slice 2, so no prediction changes yet.
  - Done on 2026-12-06: the readiness test of a linked query with its law over every valid
    certificate (`Schema/Dispatch/NestedReadiness.lean`, `LinkedRoot.readiness_run` in
    `NestedReadinessLaws.lean`). The test has four answers. A definite ending holds for every
    valid certificate, and success also gives a ranking. The uncertain ending refuses the
    query. No answer leaves the query on the evaluator of slice 2; an example is
    `SELECT 1 UNION ALL SELECT x FROM (SELECT x FROM t LIMIT ?) LIMIT 1` with NULL bound, for
    which SQLite gives the row 1 and D5 gives no ranking.
  - Done: the test for a single ranking (`LinkedRoot.onlyRanking`, with the laws
    `LinkedRoot.meaning_of_onlyRanking` and `LinkedRoot.onlyRanking_sample` in
    `NestedListing.lean`) and the bounded finder `LinkedRoot.findCertificate`
    (`Finders/NestedFinder.lean`), which checks the sample first.
  - Changed claim, D13 kind (i): the fixture `SelectDerivedCases.derived_returns` claimed a
    result for `SELECT d.customer_id FROM (SELECT sum(x) AS customer_id, count(*) AS amount
    FROM t) d` over the rows MAX_INT, -1, 1. One valid order of the sum overflows, so D6
    refuses the query. The fixture now claims the result over the rows 7, -1, 1, and
    `NestedReadinessCases.lean` has the refusal over the old rows.
  - Tests of these commits: `tests/surface_select_sources_test.py` (new fixture
    `NestedReadinessCases.lean`), `tests/model_bag_axioms_test.py`,
    `tests/model_finder_imports_test.py`, `tests/model_run_imports_test.py`,
    `tests/test_model_package.py`, `tests/test_model_ownership.py`.
  - The dispatcher still uses the evaluator of slice 2, so no prediction changes yet.
  - Done on 2026-12-06: the switch of the dispatcher (`Schema/Dispatch/NestedDispatch.lean`,
    `Query.nestedAnswer`). The statement prediction, the effect, `possibleOn`, the permitted
    output and the proof predicate of a SELECT read one nested answer. Three admission tests
    keep a statement on the answer of slice 2 when the sample can differ from the row that
    SQLite keeps: the representative of UNION, INTERSECT or EXCEPT
    (`CompoundOperator.keepsCertain`), a DISTINCT child that can keep one of two rows with
    different sort values while its parent reads their order (issue 527), and an unordered
    window on a compound with a set operator whose cut can change which visible rows stay.
  - Statements that became modeled, frozen corpora: seven records (corpus 53:
    `source-limit-uncertain`, `source-limit-second-column-uncertain`,
    `cte-uncertain-membership`; corpus 59: `permitted-control-derived-source`,
    `permitted-control-common-table`, `permitted-control-view`,
    `permitted-control-compound-term`). No prediction that was modeled before changed.
  - Authored cases: corpus 60 with 15 cases (the nested LIMIT of issue 309 through a derived
    source, a CTE and a view, two nested limits, a certain UNION, an ordered derived source
    under `group_concat`, the failing derived source of D6 with LIMIT 1 and LIMIT 0, and five
    intended refusals). Claims and the judge lock are in the judge change `qxroyltzmspp`.
  - Changed claims: `docs/records/adr-0035-slice-3-changed-claims.md` (the refusal laws read
    the dispatched answer; `Resolved.Query.outputOn_clean` gets the premise that dispatch
    selects the block evaluator, because the block can miss an error of a derived source;
    three refusals became answers; the conservative refusals of D6, issue 528).
  - Decisions of the slice that the ADR does not fix (owner told, not yet confirmed):
    readiness has four answers and "no answer" keeps the evaluator of slice 2; the three
    admission tests above; a refusal law can use the dispatched readiness; a refusal fixture
    is replaced by its new result; a positive law is narrowed only with the old premises, the
    SQLite result and the new conclusion on record; the direct projection keeps its datatype
    mismatch boundary.
  - Known differences of the sample from SQLite outside the frozen corpora (issue 526): a
    covering index changes which row a derived LIMIT gives (`SELECT v FROM (SELECT x AS v
    FROM t LIMIT 1) d WHERE v='a'` with an index on x: SQLite gives 'a', the sample gives no
    row; the permitted predicate holds for both).
  - The native recorder cannot acquire a nested window under a top-level ORDER BY or window
    (issue 529); these forms have kernel-checked SQL fixtures.
  - Tests of these commits: `tests/surface_select_sources_test.py`,
    `tests/surface_claims_test.py`, `tests/surface_permitted_results_test.py`,
    `tests/conformance_nested_results_test.py`, `tests/conformance_permitted_results_test.py`,
    `tests/mutant_guards_test.py`, and the named mutant test
    `tests/conformance_query_feature_mutants_test.py -k compound` (its two compound mutants
    follow the choice-based compound rows, commit `3c4b9655`). Four surface fixtures follow
    the new dispatch (commit `adcf4368`): two certificate proofs unfold the dispatched
    effect, the source agreement fixture imports the module that now holds
    `Query.possibleOn_agrees`, and the clock fixture compares two observations by kernel
    evaluation, because the kernel check of `rfl` on them exceeded its limit.
    Two more fixtures (commit `d6ae7114`, `ApplicationWeakBridges` and
    `ApplicationConstantClock`) use `decide +kernel` for the same reason: with `rfl`, the test
    `test_weak_query_translation_needs_frame_facts_to_become_a_simulation` passed its limit of
    120 s.
  - Slice-end checks: `just test-full` passed on the tree of commit `adcf4368` with the two
    fixture edits of commit `d6ae7114`, before the commits of slice 4
    (`/nix/store/w1msd7sz02h08k6hx9l9yyd0m199vg2g-belay-test-reports`); `just verdict`
    passed at commit `3c4b9655` (`/nix/store/g2yg4152wyaqzcbgq5jpc668x5l73rfj-belay-verdict`;
    corpus 53: 161 AGREE, 17 unsupported; corpus 59: 24 and 15; corpus 60: 10 and 5; no
    DISAGREE). The later commits of the slice change only surface fixtures, which the
    verdict does not read. These three commits had the model and the judge commits of the
    slice in one line. The later change of the commit order replaced them, so they are not
    in the line of the pull requests. Their model changes are now the changes
    `mqooltmzrtru`, `zostppkxpwoz` and `lwyoxwkymzym`, whose trees do not have corpus 60.
  - Lean code lines, scc 3.7.0, at the end of the slice: packages 92,227, tests 23,003,
    other 825, total 116,055. The slice adds 4,624 (packages 3,532, tests 1,092). The guess
    of D13 was 250 to 450. The main costs are the proofs of the demand of a compound over
    every choice of its operands, the readiness law over every valid certificate, and the restored
    end-to-end laws of the switch. Milestone row "End of ADR 0035 slice 3" in
    `docs/development/lean-simplification-goal.md`.
  - Review of the milestone row: four rounds in a row had new "must" findings of R19, all on
    the wording of the row (the cited tree, the kinds of D13, the three admission tests). The
    correction of the fourth round is in the commit "refactor: name the unordered window in
    the admission tests of slice 3" and has no review of its own; the owner is told.

- **Slice 4, done without completeness** (2026-12-06 and 2026-12-07, local commits, not
  pushed). Completeness for roots with expression readers waits for the owner's answer.
  - Done, M1 to M3: the split of the quiet-context premise for the write laws; the
    descriptors of expression subqueries with their shared keys and the P7 table
    (`Queries/Evaluation/ExpressionLink.lean`); the table run with the validity of each entry
    and the Level 1 check (`Schema/Dispatch/ExpressionTableRun.lean`,
    `Queries/Steps/ExpressionTableValidity.lean`).
  - Done, M4a: the meaning of a root with expression readers (`ExpressionRoot.meaning` in
    `ExpressionMeaning.lean`) and its soundness, sample law and Level 1 soundness
    (`ExpressionRootSound.lean`). The laws have the premise that each table read succeeds
    for each enclosing row (`ExpressionRoot.ReadsSucceed`), also for a row that no run reads.
    This is narrower than D1.
  - Done, M5a: the decidable test `ExpressionRoot.totalReads` with its law for every valid
    table, and `ExpressionRoot.readiness` with `readiness_run`
    (`Schema/Dispatch/ExpressionReadiness.lean`). At M5a, a body with a derived source inside
    did not pass the test; an example is `SELECT (SELECT v FROM (SELECT 1 AS v))`. The entry
    "the literal UNION ALL gap" below changes this for bodies with sorted literal UNION ALL
    terms.
  - Done, M6 (finder part): `ExpressionRoot.findCertificate`
    (`Queries/Steps/Finders/ExpressionFinder.lean`) tries the sample, then entries for shared
    keys, each with the Level 1 check under one budget.
  - Done, M7: the dispatch switch (`Schema/Dispatch/NestedDispatch.lean`,
    `ExpressionAdmission.lean`, `ExpressionAgreement.lean`, `PermittedSound.lean`). For a root
    with expression readers, exact rows and an error stay only when the observations are
    fixed; else the root gives a permitted sample when its reads are total, readiness gives
    done, the run has a ranking and the admission test passes; else the output is unmodeled.
    Writes keep their raw contexts. `docs/records/adr-0035-slice-4-changed-claims.md` lists
    each changed output and each restated law.
  - Tests of the commits: `tests/surface_select_sources_test.py` (fixtures
    `ExpressionTableCases.lean`, `ExpressionMeaningCases.lean`, `ExpressionReadinessCases.lean`,
    `ExpressionFinderCases.lean`, `ExpressionDispatchCases.lean`, `ExpressionWriteCases.lean`),
    `tests/surface_claims_test.py`, `tests/model_bag_axioms_test.py`,
    `tests/model_bag_imports_test.py`, `tests/conformance_permitted_results_test.py`,
    `tests/conformance_nested_results_test.py`, and the mutant test
    `tests/conformance_query_feature_mutants_test.py::test_every_subquery_mutant_changes_a_verdict`
    (the group of the mutant `outer_row_dropped`).
  - Decisions of the integrator that await the owner's confirmation: wrong exact claims on
    aggregates that read their input in scan order become permitted or unmodeled (for
    example `SELECT (SELECT group_concat(x) FROM t)`); the wrapped sum with a mixed-order
    overflow becomes unmodeled; a varying read gives a permitted output also when the final
    rows are fixed; an error output needs fixed observations; the statement
    `SELECT 7 UNION ALL SELECT count((SELECT 1 LIMIT ?)) FROM u a, u b WHERE json_valid('0')
    HAVING 0 LIMIT 1` without a binding loses its exact row 7.
  - Done, M8: removed the Lean realizability experiment (253 code lines). Its findings name
    the revision and command for replay. The native experiment stays available.
  - Done, the literal UNION ALL gap: `Occurrences.totalStructure` with
    `totalStructure_guarantees` (`Queries/Steps/ExpressionStructureTotal.lean`) lets a body
    with sorted literal UNION ALL terms pass the total-read test, and the admission test
    accepts it. A tied scalar or a cut `IN` on a raw table stays unmodeled.
  - Done, the experiment: `experiments/realizable-results/lean/` is deleted (253 Lean code
    lines). `experiments/realizable-results/README.md` names the revision at which the four
    modules and `Axioms.lean` built.
  - Done, the judge part: corpus 61 with four authored cases (a scalar and an `IN` subquery
    over a tie, correlated and uncorrelated), their claims and the judge lock
    (`conformance/authored_expression_results.py`, `conformance/expression_result_evidence.py`,
    `tests/conformance_nested_results_test.py`). These files are in the judge commits
    "test: record tied expression subquery results in corpus 61" and "refactor: share the
    corpus part for tied expression reads". The judge commits of slices 3 and 4 are above all
    model commits, so a model revision does not contain corpus 60 or corpus 61.
  - Done, fixtures after the dispatch switch: `S6RulesQueryPattern.lean`,
    `CertificateAfterDrop.lean` and `SuccessBalanceObservation.lean` apply the laws with their
    new premises; the second copy of `statementContext_aggregates` is removed.
  - Checks of the slice end at commit `af1c9137`, which had the model and the judge commits.
    The later change of the commit order replaced this commit, so it is not in the line of
    the pull requests. Its model change is now the change `plzsylskxxuq`, whose tree does not
    have corpus 60 or corpus 61. On the tip of the judge commits after that change, the
    packages, the judge files and the tests are the same as in `af1c9137`; the ADR, the
    milestone row, this file and review records differ.
    `just test-full` passed, and
    `just verdict` passed with 5,822 AGREE, 2,104 MODEL_UNSUPPORTED and no DISAGREE; the four
    records of corpus 61 are AGREE. The test `test_stateful_modes[True]` of
    `tests/conformance_generation_test.py` failed two earlier runs on its limit of 120 seconds
    for one Lean compile while other test groups ran; it passed when it ran alone. The
    subquery mutant test (`test_every_subquery_mutant_changes_a_verdict`) ran by name on this
    machine. Its result is pending until the Nix mutant suite of CI reports after the push.
  - Limitations kept or introduced: issues 530 and 531.
  - Open: completeness, the Level 1 completeness law and the exact listing for roots with
    expression readers; the text of the ADR for the staged slice (needs the owner's
    acceptance).
  - Checks before the pull requests, on the tree with the model and the judge commits:
    `just test-nix` passed (98 tests) and `just test-scheduled-checks` passed.
  - Maintained Lean code at the end of the slice, scc 3.7.0, local count: packages 94,383,
    tests 23,967, other 572, total 118,922 (end of slice 3: 116,055).
- 2026-12-07, slice 4, stage 2, first part (local commits on top of the judge commits of
  pull request 533; pull requests 532 and 533 hold slice 3 and stage 1):
  - `ExpressionRoot.complete`: under `ExpressionRoot.Success`, each ranking that
    `ExpressionRoot.meaning` permits has a valid certificate whose run ends with `.done`, has
    a ranking and gives the same canonical ranking. The law also covers a root without
    readers. `ExpressionRoot.check_complete` is the completeness half of Level 1.
  - `ExpressionRoot.Success` says that each valid certificate succeeds and that each valid
    table gives successful reads on all enclosing rows. `ExpressionRoot.success_of_readiness`
    proves it from the two tests of the permitted-sample branch of the dispatcher
    (`totalReads`, readiness `some .done`). Thus each statement with a permitted output of
    stage 1 has both laws without a new test.
  - The proof collects the finite set of enclosing rows that one derivation reads, makes one
    table entry for each distinct key by height, and keeps the sample at all other keys.
  - Kernel examples in `tests/surface/Queries/Tests/ExpressionCompleteCases.lean` and
    `ExpressionSharedCompleteCases.lean`: `SELECT (SELECT group_concat(x) FROM t)` on rows 1, 2
    permits `1,2` and `2,1`, each with a passing certificate; the tied scalar permits 9 and
    3; for the correlated scalar and the correlated `IN` of corpus 61, two outer rows with
    the same key get the same answer in each permitted ranking; an independent tied scalar
    that two outer rows read does not permit 9 on one row and 3 on the other.
  - No definition that the runner evaluates changed. The meaning, the dispatcher, the public
    outputs, the finder, the judge and the corpora are unchanged.
  - Tests of the commits: `tests/model_bag_axioms_test.py`,
    `tests/surface_expression_completeness_test.py`, `tests/model_bag_imports_test.py`,
    `tests/model_finder_imports_test.py`, `tests/model_run_imports_test.py`. They ran; the
    results are pending until the Nix checks of CI report after the push.
  - Maintained Lean code, scc 3.7.0, local count: packages +1,184, tests +171.
  - Open in stage 2: the exact listing of alternatives for these roots (issue 531).
- 2026-12-07, slice 4, stage 2, second part (local commits on top of the first part):
  - `ExpressionRoot.listings` lists the canonical rankings of an admitted root within a work
    budget (`expressionListingBudget`, 4,096 units). `ExpressionRoot.mem_listings_iff`: a
    ranking is in a returned list exactly when `ExpressionRoot.meaning` permits a ranking
    with that canonical form. `ExpressionRoot.listings_ne_nil`: a returned list has a member.
    Both laws hold for each budget. When the lister declines, the output stays the permitted
    sample of stage 1.
  - The lister covers a root that projects or filters the one-row seed or one unconditional
    scan of a current or initial table, with one expression descriptor: an independent
    ungrouped `group_concat` on the seed, a scalar read of a fixed ranking with ties, or a
    membership read that depends on the enclosing row, also through a window that cuts a tie.
    Each distinct enclosing key chooses once; rows with the same key share the choice.
  - `NestedAnswer.rows` carries the sample and the optional list. `Query.possibleOn` and
    `Query.outputOn` use the list; the prediction path keeps the sample rows in execution
    order. `ExpressionRoot.listings_agree` has one more premise, the agreement of the root
    sources, which its callers already have.
  - Changed public outputs, with `t(x)` = 1, 2 and `o(g)` = 1, 2, 1 and
    `V` = `(SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1)`:
    `SELECT (SELECT group_concat(x) FROM t)` gives `oneOf` of `1,2` and `2,1` (before: permitted
    `1,2`); the same subquery compared with `'never'` in WHERE gives the exact empty result;
    `SELECT (SELECT v FROM V ORDER BY k)` gives `oneOf` of 3 and 9; the correlated scalar and
    the correlated `IN ... LIMIT 1` on `o` each give two alternatives, in which the two rows
    with `g` = 1 agree. `docs/records/adr-0035-slice-4-changed-claims.md` has the old and new
    expectations. Three expectations of `ExpressionDispatchCases.lean` changed from
    `.permitted` to the stronger `.oneOf`.
  - Kept as a permitted sample: an eight-row concatenation (8! orders) and a scalar with
    thirteen distinct enclosing keys (8,192 assignments), both over the budget. Still
    unmodeled: rows 3 to 6 of issue 531 (a body with HAVING or GROUP BY, and an aggregate
    root with the reader in WHERE).
  - No prediction changed: the judge, the corpora and the claims are unchanged.
  - Tests of the commits: `tests/model_bag_axioms_test.py`,
    `tests/surface_select_sources_test.py`, `tests/surface_expression_completeness_test.py`,
    `tests/model_bag_imports_test.py`, `tests/model_finder_imports_test.py`,
    `tests/model_run_imports_test.py`. They ran; the results are pending until the Nix
    checks of CI report after the push.
  - Maintained Lean code, scc 3.7.0, local count: packages +980, tests +65.
  - Open: the owner's acceptance of the amendment of D11, which now has the bound of the
    listing.
  - Checks at the end of the slice, on the tree with the model commits below the four judge
    commits: `just test-full` passed in its second run. In the first run,
    `tests/conformance_generation_test.py::test_stateful_modes[True]` exceeded its limit of
    120 seconds while other test groups ran; the other 87 tests of its group passed.
    `just verdict` passed with `integrity/judge.lock.json` unchanged: 5,822 AGREE, 2,104
    MODEL_UNSUPPORTED, no DISAGREE. The mutant test
    `tests/conformance_query_feature_mutants_test.py::test_every_subquery_mutant_changes_a_verdict`
    ran on the host; its result is pending until the daily CI run.
  - Milestone row in `docs/development/lean-simplification-goal.md`: packages 96,547, tests
    24,203, other 572, total 121,322 (local count).
  - Checks before the update of the pull requests, on the same tree: `just test-nix` passed
    (98 tests) and `just test-scheduled-checks` passed (56 tests).
- **External review of slices 3 and 4, addressed** (2026-12-07).
  - Findings 1 and 2 (wrong exact results of the block evaluator for an aggregate that reads
    an order that SQLite does not fix, issue 494): dispatch gives each such statement to the
    linked answer and refuses it when the link has no answer (`Query.linkedAnswer`,
    `Query.structuralAnswer`, `Query.orderFixed`). Commits: "fix: refuse order-sensitive
    reads that the block evaluator answered exactly" and three refactor commits after its
    reviews. Changed claims and the right exact outputs that the fix loses:
    `docs/records/adr-0035-slice-3-changed-claims.md`, sections "Exact block results that
    became samples or refusals" and "A NULL alternative that SQLite cannot return". The
    losses need an owner decision.
  - Finding 3 (the fallback to the block evaluator rests on resolver invariants): issue 534.
  - Findings 4 and 5 (tied scalar and membership reads on tables, and set operators with a
    tied representative, stay unmodeled): confirmed against SQLite 3.51.0. They were
    unmodeled before ADR 0035, so no output is lost. Issue 538 has the three options; the
    owner decides.
  - Finding 6 (the scalar lister keys a read on all cells of the enclosing row, so a list
    can have results that SQLite cannot give, and thirteen rows exceed the budget): issue
    535. The list is a superset, so no claim over all listed results is wrong.
  - Finding 7 (right outputs lost by the total-read test): already in
    `docs/records/adr-0035-slice-4-changed-claims.md` and issues 530 and 531.
  - Finding 8 (surface bridges need `coveredWith`): issue 537. Finding 9 (cost of the
    finders): issue 536.
  - Finding 10 (documents): the ADR text of stage 2 names the bound of the listing as a part
    of the amendment of D11; this file and the milestone rows cite the tested commits and
    say that the later change of the commit order replaced them; the README of the
    realizability experiment names the replay revision by the title of its commit. Time
    limits of tests: issue 539.
  - Two defects of the fix that the slice-end checks found: the support proof
    `tests/surface/Queries/Evaluation/SelectOneWhereSupport.lean` did not unfold the linked
    answer, and the absent-link case of `Query.structuralAnswer_agrees` used `rfl`, which
    took 42 seconds of kernel time in a local measurement. Both have their own commits.
  - Tests of the commits: `tests/surface_select_sources_test.py`,
    `tests/surface_select_rules_test.py`, `tests/surface_assertion_examples_test.py`,
    `tests/test_model_ownership.py`, `tests/docs_test.py`. They ran on the host.
  - Maintained Lean code, scc 3.7.0, local count: packages 96,551, tests 24,203, other 572,
    total 121,326 (4 lines more than the last milestone row).
  - Nix checks on the tree of the judge commit `542847d5`: `just test-full` passed. The
    later insertion of the commit of this entry below the judge commits replaced that
    commit. At the push of this entry the judge tip was commit `977a32ec` (change
    `luvtpvzl`), and its tree differed from the tested tree only in this file and in one
    review record.
    `just verdict` gave 5,822 AGREE, 2,104 MODEL_UNSUPPORTED and no DISAGREE, the same
    counts as at the end of stage 2. The mutant test
    `test_every_subquery_mutant_changes_a_verdict` passed on the host.
  - Time limits: `just test-full` passed in the eleventh run. After the two defects above
    were fixed, each failure was a time limit while a second task used four of the eight
    processor cores: the setup of `tests/test_model_ownership.py` (90 seconds for one module,
    300 seconds for the fixture), `test_stateful_modes[True]` (120 seconds), two cases of
    `tests/conformance_progress_views_test.py`, and the limits of three surface test groups.
    A failed group stops the build of the package, so each new run built the package again
    in parallel with the same tests. One run with `--keep-going` completed the other groups,
    and the next plain run passed. Issue 539 has these limits.
  - Open: the owner's decisions on the lost outputs of the fix of findings 1 and 2, on the
    options of issue 538, and the decisions that the entries above name.
- 2026-12-08: External review of the ADR after slices 3 and 4, and a second external report.
  No Lean file changed.
  - Six findings on the ADR (all R19) are addressed in the amendment of 2026-12-08 of
    `docs/adr/adr-0035-composable-bag-results.md` (changes `puxmytzr`, `uptsrtsl`,
    `ouopxyox`, `qnmotqot`, `wsslqnpy`). The amendment states what the code does: the
    two-step selection of the path and the three readiness checks (D6), the two new sources
    of a listed form (D3, D9), the full-prefix key of slice 4 against rule 13c (D5, issue
    535), the refusal of flagged queries outside the D11 shapes (D5, issue 538), the two
    cases of stage 1 that keep the block answer, the structural refusal rule and the
    total-read test (D11). It changes no decision. When the amendment was written, the
    owner had not accepted it or the amendment of 2026-12-07; the decision below accepts
    both. The losses that the text records are not accepted.
  - The same review: the status entry above no longer cites the replaced judge commit as
    the current one, and the goal file has a row for the count after the review, 121,326.
  - Review: the amendment commit had 8 "must" findings and the three correction commits
    had 3, 1 and 1; each is fixed. That is four rounds in a row with new "must" findings,
    so the work stopped for the owner. The owner then asked for reviews until no "must"
    finding remains. The fifth round, on the last correction (`wsslqnpy`), had no findings.
  - Second report (design and research): no code change. Its items map to issues 530, 534,
    535, 536, 537 and 538, which have a comment each where the report adds facts. New
    issues: 542 (linked readiness reads no rows of the child), 543 (the expression finder
    proposes each table of m entries m! times; measured 4, 14, 80, 634 checks for 1 to 4
    keys on the host), 544 (the four design proposals and the research directions, with
    measured sizes and a pilot for each).
  - Test of the commits: `python3 -m pytest tests/docs_test.py`.
  - Owner decision of 2026-12-08: both amendments are accepted as a record of the code.
    The lost right outputs and the options of issue 538 stay open, and issue 535 keeps the
    correction of the key. The ADR names the acceptance at each amendment.
  - Open for the owner: the decisions of the entries above; which pilots of issue 544 to
    start.

## Correction of ADR 0035 D3

- D3 gave a type without the proof; the ADR is corrected in the same commit as this note, and
  the owner is told. `Bag.groupBy` takes the proof that the relation is an equivalence:
  `groupBy (same : α → α → Bool) (equivalence : Equivalence fun a b => same a b = true) :
  Bag α → Bag (Bag α)`. D3 gave the type `(α → α → Bool) → Bag α → Bag (Bag α)`. A function on
  bags must give one value for each arrangement, and the groups of a relation that is not an
  equivalence depend on the arrangement, so the definition needs the proof. The kernel ignores
  the proof, so `decide +kernel` evaluates the groups.

## Decisions of slice 1 that the ADR does not fix

- The interface is a structure `Step Input Choice Run Source Result` with the fields `form`,
  `shown`, `meaning`, `valid`, `default` and `stepWith`; its law is the separate structure
  `Step.Lawful` (`meaning_iff` and `valid_default`). The law constrains the meaning only on the
  forms of the inputs of the evaluator.
- A combinator is a step: a certificate of a composed step is the tuple of the choices of its
  parts (pairs and lists), so `checkWith`, the search and the finders apply to each composed step.
- `Step.pair` and `Step.all` take one input; their laws need the same form for the parts. For
  steps on different parts of an input, each part of the pair is a chain of its own projection
  (`Step.det`) from the common input and its step.
- `Step.once` is a chain of `Step.keepInput` and `Step.readBlock`. The block is a family of steps
  indexed by the run of the choosing step; its conditions (`Step.BlockLawful`) need one `form`,
  one `shown` and a meaning `meaningAt` of the chosen result for each member of the family.
- `checkWith` compares with an argument `same : T → T → Bool` (canonical equality in slice 2), and
  `Step.Permitted s same l out` is "a permitted result compares the same as `out`".
- The search returns `SearchOutcome` (`found c`, `exhausted`, `stoppedAtLimit`); the limit counts
  checks. A finder proposes lists (decoded choices first, then candidates). Composed finders take
  a function for the parts of a result where the whole result does not give them (`middle`,
  `split`). The decoders of `Finder.each` and `Finder.all` can repeat candidates.
- Certainty tests have no combinators in slice 1; slice 2 gives the test of each step.

## How a failing step fits (D6)

D1 has two kinds of failure: a run with a fault (its fault, overflow or mismatch, or the fault of
its source rows), and no run at all (`Query.source` gives `none`, for example for a derived source
whose run fails). A source with zero rows gives a run that is present; the fault flags of that run
are still checked, as for each other run.

- **A run with a fault.** The fault is part of the run value. The plan for slice 2 is a run type
  that holds the fault and the value that the evaluator gives with it today. `checkWith` takes
  `fails : R → Bool`, which reads the fault and rejects a failing run; `Step.checkWith_sound`
  holds for each `fails`, and `Step.checkWith_complete` needs that no valid choice fails (D6,
  first case). In a chain, the run of the first step is the input of the second, so its fault
  reaches the second step, which can keep it in its own run.
- **No run.** Slice 1 has no case for it. A run type with an option (`Option`) keeps "no run"
  apart from a run with a fault and from a run with zero rows, and `fails` is true on `none`.
  `shown` must then give a result for `none`. When a valid choice gives `none` on an input,
  `Step.Lawful` makes the meaning permit `shown none` on that input. The exact law conflicts
  with the meaning only when the meaning does not permit `shown none` there. Two options
  exist. One option is a second law of a step, of the form of the theorems of
  D1 (sound for the runs that do not fail, complete where no valid choice fails), with
  combinators for it; D8 gives one law for each step, so that option is a proposed deviation
  pending an owner decision. Another option keeps the exact law for the steps and handles "no
  run" at the level of the query: in the theorems of D1, in the Level 1 check (which rejects a
  certificate with no run through `fails`), and in the readiness check of D6.

**Decision for slice 2** (2026-11-30): the second option. The law of a step stays exact, so
D8 keeps one law for each step and no deviation is needed. `fails c` of a query is as D1 defines it,
read on the evaluator with the certificate: no run, a fault of the source rows or of the run, an
overflow, or a mismatch; and the theorems of D1, the Level 1 check and the readiness check read it.
The value of a `sum` step that overflows stays the NULL of `Aggregate.eval`; the meaning can permit
a result there, as D6 says for a failing certificate. In slice 2 only the overflow of `sum` depends
on a choice.

## Where the interface may not carry a step of D4 or D5

- A step whose meaning does not permit the result that a failing run of a valid choice shows,
  for example `shown none` for a valid choice with no run: the law is exact over the value of
  each valid run, including failing runs. Such a step needs one of the
  options of "How a failing step fits".
- A step whose validity depends on a later step, or a choice shared across blocks that `once` does
  not index: `once` shares a choice only with one block on the same input.
- `Step.pair` and `Step.all` need equal forms; for the operands of a compound with different
  inputs, each operand needs its own projection chain first.
- Steps that differ in their choice type cannot be in one `Step.all` list; they need nested pairs.

## General forms of the new statements

- `Bag.traverse_ofList`: for each `f : α → ND β` and list; the choice of a bag is the choice of any
  list of it (`List.mapM`). `Bag.mapM_apply` states `List.mapM` over `ND` for each function.
- `Bag.flatMap_ofList_ofList`, `Bag.product_eq_flatMap`: for each function and bags.
- `Bag.pick_map_perm`: for each equivalence, each function constant on classes, and any two picks
  of a list (not only `firstOfEach`). `Bag.filter_same_eq`: for each equivalence.
- `Bag.mem_groupBy`, `Bag.card_pos_of_mem_groupBy`: for each equivalence and bag.
- `Bag.groupBy_eq_of_partition`: for each partition of a list into classes, in any order of the
  classes and of the rows of each class; slice 2 can use it for `groups` of the evaluator.
- `ND.certain_iff`, `ND.certain_bind` (certainty of `f a` needed only for the results of `m`),
  `ND.bind_mono` (both arguments), `ND.bind_of_apply`: for each `ND` value.
- `Bag.map_arrange_sample`: for each list function over an arrangement; `take_sample`,
  `aggregate_sample`, `distinct_sample`, `Ranked.rank_sample` are its instances.
  `Ranked.window_sample`: for each window and list of tie groups.
- `Step.lawful_chain`: for each pair of lawful steps whose link is pointwise
  (`s₂.form r = s₁.shown r`). `Step.lawful_each`: for each lawful step. `Step.lawful_pair`: for
  each two lawful steps with equal forms. `Step.lawful_all`: for each list of lawful steps with one
  form. `Step.lawful_once`: for each lawful choosing step and each family that meets
  `Step.BlockLawful`, whose conditions need the meaning only on the forms of the inputs.
- `Step.lawful_det`: an equivalence, not only one direction.
- `Step.checkWith_sound`: for each `fails` and `same`; `Step.checkWith_complete`: for each reflexive
  `same` and input on which no valid choice fails.
- `search_found`, `search_exhausted`, `search_stopped`, `search_ne_stopped`: for each Boolean check,
  limit and list of candidates. `Step.searchWith_found`: for each list of candidates.
  `Finder.search_found`: for each finder.
- 2026-12-02, the end of slice 2 and of the work before the stop.
  - `Run.sampled`: when the first output of a run is `Output.permitted r`, `Run.permits r`
    holds. A run with no output, or with any other first output, has no condition. So the
    test that refutes a claim about a successful result (`SufficientTest.returnsResult`)
    gives `fails` for a permitted sample that fails the property. Without it the screen did not
    decide the GROUP BY claim of `tests/surface_sampling_test.py`.
  - `tests/query_claims_theorems_test.py` states the row laws with the predicate of the
    statement. The Nix claims suite has the fixture `PermittedOutputs.lean`.
  - Pull request layout: the commits of the corpus are divided. The authored cases
    (`conformance/authored_permitted_results.py`) and their test with the judge's comparison are
    in the model work. Corpus 59, its claims, the writer `conformance/permitted_result_evidence.py`,
    its writer test and `integrity/judge.lock.json` are one commit on top, the judge pull
    request, as in the pull requests of ADR 0030. The claims of corpus 59 need the model of
    slice 2: the verdict of the judge change alone, on the model of slice 1, fails. The owner
    decides between two options: to stack the pull requests again as D10 and the task file
    specify (the judge change first, with the authored cases), or to approve an exception to
    D10 with its date, which the task file then records.
  - Checks run locally before the pull requests: `just dev-build`, `just test-full`,
    `just dev-verdict`, and by name the mutant tests of the changed tables
    (`test_every_comparison_mutant_changes_a_verdict[integer_as_double]`,
    `test_each_query_mutant_changes_a_verdict[aggregates]`,
    `test_every_distinct_having_mutant_changes_a_verdict`,
    `test_derived_source_mutant_changes_a_verdict[source_uncertainty_ignored]`), then
    `just verdict`, `just test-nix` and `just test-scheduled-checks`. The pull requests cite
    the Nix results.
  - Open for the owner: compiled code cannot decide a claim about a query (group S02), which
    the amendment of D9 causes and which is not among the losses approved on 2026-11-30.
    The proof change of part T for `AddCustomerInstances.lean` is not applied.
- 2026-12-04, the corrections after the external review of slice 2. The review had five findings.
  - Finding 1, the screen of `#sql_check` could not compile a claim with a row assertion in a
    postcondition. `Check.SufficientTest.check` and `Check.SufficientTest.domain` now take tests
    of the postcondition and the precondition, and `Programs/Claims/AssertionTests.lean` gives
    tests for `Output.hasRows`, `Output.hasNoRows`, `Holds.inContext`, `Holds.reached`,
    `Holds.inContextSince`, `Holds.reachedSince` and the assertions `holds`, `holdsInContext`,
    `holdsSince`, `holdsInContextSince`, `andOk` and `ifOk`. `Check.testOf` unfolds a named
    claim one definition at a time when no instance matches it.
  - Finding 2, `Output.returnsResult` held vacuously at a permitted output with an empty
    predicate. The arm is now `property sample ∧ ∀ result, permits result → property result`,
    with the law `Output.returnsResult_permitted_iff` for a predicate that admits the sample.
    `Output.hasRows_not_hasNoRows` and the two SELECT result bridge laws have no premise on the
    sample. The field `Run.sampled` and the law `Sql.runFrom_sampled` are removed. The second
    amendment of D9 states this rule and awaits the owner's acceptance.
  - Finding 3, the compiled test ran each program two times through four files with the same
    recursion. One structural traversal now gives the three-valued outcome with its two
    proofs. `CheckWithoutPermitted.lean`, `OutputsWithoutPermitted.lean`,
    `SucceedsWithoutPermitted.lean` and `ListsOutputsDecision.lean` are deleted (344 lines).
    Compiled code tests query claims with `Run.testResult`, `Holds.test`, `Empty.test` and
    `Fails.test`; `Run.testResult_exact` excludes the undecided outcome on listed outputs. The
    report of `FilteredDuplicateKeyExamples.lean` uses `Holds.test`.
  - Finding 4, the laws `Query.subqueryRun_clean` and `Query.subqueryRun_of_faultless` took the
    record test of DISTINCT, which is stronger than EXISTS and IN without a window need. The
    new law `Query.subqueryRun_of_certainRows` takes the row test and gives the certainty flags
    as terms; the two older laws are its corollaries with unchanged statements. The record
    test stays for the readers that see the order. `SelectExistsCases.lean` has an EXISTS
    example whose DISTINCT rows are certain while the records are not.
  - Finding 5: rows A07, A09 and A10 of `docs/records/select-automation-acceptance.md` name
    the claims that the Lean files have. The proof of the SELECT output in
    `AddCustomerInstances.lean` fixes the catalog and the rows and uses `decide +kernel`; the
    statement is the same. The order of the pull requests is still the owner's decision.
  - Tests of the commits: `tests/surface_check_screen_test.py` (new fixture
    `Tooling/Tests/CheckContextScreens.lean`, new claims in `CheckPermittedScreen.lean`),
    `tests/surface_execution_test.py`, `tests/surface_permitted_results_test.py`, and the
    surface tests of `SelectExistsCases.lean` and `AddCustomerInstances.lean`.
  - Maintained Lean code, scc 3.7.0, local count: packages 90,227, tests 22,510, other 825,
    total 113,562.
  - Open for the owner: accept the second amendment of D9; decide whether group S02 is
    retained with the three-valued tests in place of a compiled `Decidable` instance; decide
    the order of the two pull requests against D10.
- **Owner decisions of 2026-12-08 after the two amendments, and issue 543.**
  - Issue 538: option (b), the judge checks that the native result is in the meaning. The
    finder fixes come first (issues 543 and 536); the judge change is its own pull request.
  - The lost and weakened outputs of issues 530 and 531 are accepted for now. The issues
    stay open. The fix of issue 530 waits for the pilot of proposal 1 of issue 544.
  - A statement that fails in some valid orders and gives a result in others keeps the
    refusal of D6. Proposal 3 of issue 544 gets no pilot now.
  - Work order: issue 543, issue 542, then the pilot of proposal 1 of issue 544.
  - Later the same day: the lost outputs of the fix of issue 494 are accepted for now
    (the join shape is issue 545), the second D9 amendment is accepted, and the order of
    the pull requests is approved as an exception to D10 for slices 2, 3 and 4. The ADR
    has all decisions of the day (Owner decisions). Not decided: slice 5.
  - Issue 542: commit "fix: check a parent block on the rows of its derived source (issue
    542)". Review: no "must"; two "should" (each error in its own case of
    `Query.checkedBlockEnding`; the ADR table of the structural refusal rule), fixed in the
    next commit. The `sum(1)` statement of the issue stays unmodeled.
  - Issue 543, done. Commits: "fix: build each table of the expression finder one time
    (issue 543)" and "refactor: keep taller keys selectable after a smaller key (issue
    543)". The finder builds each set of entries one time. Tests:
    `tests/surface/Queries/Tests/ExpressionFinderCases.lean` through
    `python3 -m pytest tests/surface_select_sources_test.py`. Reviews: no "must"; one
    "should" (a test for the order by body height), fixed in the second commit.
- **Issue 542.** For the four IDs in the slice 3 changed-claims record, both
  `json_group_array(id)` queries give a permitted sample of `[1,2,3,4]`. This applies
  with and without the child's `ORDER BY id`. Block readiness is invariant under a
  permutation of the source rows. The linked check uses this law when a successful
  child supplies a fixed bag. The parent sum with order-dependent overflow stays
  unmodeled. The skipped overflowing operand still gives no NULL alternative.
  The constant sum over a concatenation stays unmodeled because the child bags differ.
  Surface tests: `test_derived_cases` in `tests/surface_select_sources_test.py`,
  including `NestedDispatchCases.lean`.
- **Slice 5 (owner decision of 2026-12-08).** Slice 5 does not start now. The ADR records
  the decision in "Owner decisions".
- **Pilot of proposal 1 of issue 544.** Done as a local experiment (change `mounqqtw`, not
  in a pull request). The result is a comment on issue 544.
- **Issue 536.** The finders pass visible result cells through direct scalar reads and
  derived columns. Hidden cells give no decoding hint. The block finder accepts a partial
  row and keeps enumeration as its fallback. Surface tests: `test_expression_finder`
  and `test_derived_cases` in `tests/surface_select_sources_test.py`.
