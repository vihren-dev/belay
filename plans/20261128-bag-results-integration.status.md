# Status: integration of query results as bags

Created 2026-11-28.
Task: [20261128-bag-results-integration.task.md](20261128-bag-results-integration.task.md).
Specification: [ADR 0034](../docs/adr/adr-0034-bag-results.md). Status: DONE (2026-11-29).
Slice 1 gives the bag module, and the compiler reads the imports of the module (owner decision of
2026-11-29). Slice 2 gives ranked results in the model. The owner accepted the measured line
increase on 2026-11-29, and the simplification goal records it. The end checks of the rebased
commits and the checks of the task end pass. The implementation pull request #492 is stacked on
the ADR pull request #491 (stack 493).

Relevant sources: `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/` (the bag module; the
prototype `experiments/bag-results/Bags/` is deleted),
`packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/Output.lean`,
`packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/RowOrder.lean`,
`packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Evaluation/PossibleResults.lean`,
`packages/belay-sqlite-model/Belay/Sqlite/Model/Programs/Claims/QueryOutputs.lean`,
`packages/belay/Belay/Sqlite/Programs/Claims/ProgramQueries.lean`,
`packages/verifier-conformance/VerifierConformance/Tooling/Conformance/PossibleOutputs.lean`,
`conformance/possible_result_mutants.py`.

## Progress

- 2026-11-28: the owner accepted ADR 0034 ("Implement the ADR") with the recommended option of
  each owner decision. Task and status files.
- 2026-11-28: review 20261128T175826Z-a353f9bb (5 must, 1 should) of the task: slice 1 may
  register the new modules in `lakefile.toml` and the root module; `fits` passes when the model
  gives no possible results; the checks follow the cadence of `CLAUDE.md`; the axiom test
  rejects each axiom outside the allowed three; the prototype's own instance of bag equality has
  no separate timing;
  predictions and verdicts are separate requirements.
- 2026-11-28: review 20261128T175958Z-ed0186ce (1 must, 2 should): the axiom test checks each
  requested theorem by its name; the benchmark timed `List.isPerm` through `List.decidablePerm`.
- 2026-11-28: review 20261128T180046Z-89274596 (0 must, 1 should): the ratio of the two decisions
  with its row counts.
- 2026-11-28: slice 1 starts at `7726574c`. Code lines (scc 3.7.0, `Code`): packages 78,290
  (model 60,184, surface 14,985, SQL text 1,945, conformance 1,042, documentation tools 134),
  tests 21,210, other maintained Lean code 1,915; total 101,415 in 2,020 files.
- 2026-11-28: slice 1, the bag module. `Belay/Sqlite/Model/Bags/` has the 16 files of the
  prototype without `Select.lean` and `Examples.lean`, in the namespace
  `Belay.Sqlite.Model.Bags`, and 5 files of enumerations with their membership laws: `rankLists`
  (`RankLists.lean`), `subBagsOf` (`SubBags.lean`), `windowResults` with its SQLite form
  (`WindowResults.lean`), and `distinctResults` (`DistinctPicks.lean`, `DistinctResults.lean`).
  `BagExamples.lean` decides small examples with `decide +kernel`. `lakefile.toml` and the root
  module register the modules. `experiments/bag-results/Bags/` is deleted. The findings name the
  last recorded Nix build that audits the prototype, of `8e2fffe7`, and `7726574c` as the last
  revision with the prototype, whose experiment and model package are those of `8e2fffe7`. Tests:
  `tests/model_bag_axioms_test.py` (new, suite `model`), `tests/test_model_package.py`,
  `tests/docs_test.py`, `tests/test_ci_scope.py`, `tests/test_nix_test_targets.py`,
  `tests/test_test_ownership.py`, `tests/test_source_identity_derivations.py`.
- 2026-11-28: review 20261128T183354Z-d8ab4904 (7 must, 1 should) of the bag module: the import
  test reads nested files and the imports in the header (indented, with the modifiers of the
  module system and `all`; the fix of the next round adds imports across lines and comments); `card_take` and the three window counts state
  that a result exists; a proof sketch for each module theorem that other proofs use; the
  docstrings of `windowResults` (leading empty groups) and `distinctResults` (an equivalence);
  the findings name the recorded build and the last revision with the prototype. Tests:
  `tests/test_model_package.py`, `tests/model_bag_axioms_test.py`, `tests/docs_test.py`.
- 2026-11-28: review 20261128T184105Z-b8cceb65 (5 must, 1 should): the import test reads the
  header of each file with one module for each import, an import across lines and block
  comments, nested comments and imports after the header, which it does not count; the next
  round corrects the modifiers. `card_take`,
  `card_window` and the module docstrings of `Choice.lean` and `SqliteWindow.lean` say that the
  rows can differ between permitted results, not that they are undetermined; the proof sketch
  of `allEqual_iff`. Tests: `tests/test_model_package.py`, `tests/docs_test.py`.
- 2026-11-28: review 20261128T184623Z-0bfbda85 (2 must, 2 should): the reader of import
  declarations is in `tests/lean_imports.py`. It reads names with escaped parts (`import«Init»`,
  `import «Init».«Data».Fin.Basic`) and the modifiers that Lean 4.34.1 accepts, `public` and
  `meta`, and `import all`; Lean rejects `private import`. The regression header starts with
  `module`. Its expected list is the one that `lean --deps` printed for the header with Lean
  4.34.1. Tests: `tests/test_model_package.py`.
- 2026-11-28: slice 2 starts at `4ffa1770`. Code lines (scc 3.7.0, `Code`): packages 79,910
  (model 61,804, surface 14,985, SQL text 1,945, conformance 1,042, documentation tools 134),
  tests 21,210, other maintained Lean code 593; total 101,713 in 2,024 files. The fix of the
  last slice 1 review comes before slice 2 and changes no Lean file, so these counts stay.
- 2026-11-28: slice 2, one sort. The model sorts with the bag module's `Bags.stableSort` and
  `Bags.insertStable`. `Shared/Execution/QueryEval.lean`, which held the model's copies, is
  deleted, with the copies of their five laws in `QueryLaws.lean`. The callers, the surface,
  the surface tests and the `without_rowid` and `possible_result` mutant texts use the bag
  module's names. The model-only laws `stableSort_of_total`, `stableSort_map`,
  `insertStable_length`, `insertStable_of_total` and `stableSort_eq_of_perm` keep their names.
  The SELECT source map links the bag module's sort. Tests: `tests/mutant_guards_test.py`,
  `tests/test_model_package.py`, `tests/docs_test.py`.
- 2026-11-28: review 20261128T185722Z-2ceb9147 (3 must, 2 should) of the one sort: the duplicate
  `Resolved.stableSort_eq_of_perm` is gone. `Shared/Execution/RowOrder.lean` replaces
  `Shared/Execution/PossibleResults.lean` and `Queries/Evaluation/NormalFormLaws.lean`: it has
  `compareNormal`, `compareRows`, their laws, the sort order `Resolved.rowOrder` of the bag
  module and `normalForm`, whose law `normalForm_eq_iff_perm` uses
  `Bags.SortOrder.stableSort_eq_of_perm`. The instance `Std.TransCmp Value.compare` moves to
  `Shared/Execution/Comparison.lean`, next to `Value.compare`. The docstring of `Bags.stableSort`
  names no consumer; the SELECT source map links the sort laws and `RowOrder.lean`; this file
  gives the state of each slice and the counts at the start of slice 2. Tests:
  `tests/test_model_package.py`, `tests/docs_test.py`, `tests/mutant_guards_test.py`.
- 2026-11-28: review 20261128T190454Z-8a8d5a98 (3 must, 1 should): the kernel-cost benchmark of
  the experiment imports `Shared/Execution/RowOrder`; `normalForm` and its law use
  `rowOrder.le`; `realBits` lists each constructor of `Value`; the source list of this file
  names `RowOrder.lean`. Tests: `tests/test_model_package.py`, `tests/docs_test.py`.
- 2026-11-28: review 20261128T190927Z-63e7179f: no findings.
- 2026-11-28: slice 2, the bag module for ranked outputs. `Bags/RankLists.lean` proves
  `arrange_rankLists`: for a total and transitive order, the tie groups of `rankLists`, each as
  a bag, permit exactly the permutations of the rows that are sorted by the order. `Bags/Ranked.lean` adds `arrange_map_ofList` and
  `mem_toBag_of_arrange` (the rows and the count of the bag of all rows are those of each
  permitted list). The new `Bags/Permits.lean` decides whether ranked rows permit a list
  (`permits`, `permits_iff`). `Bags/Bag.lean` decides whether each row of a bag has a decidable
  property. `Shared/Execution/RowOrder.lean` declares `rowBagDecEq`, the decision of equal bags
  of rows through their samples, with a higher priority than the decision through permutations;
  `Shared/Execution/RowOrderExamples.lean` checks that instance search chooses it. Tests:
  `tests/model_bag_axioms_test.py`, `tests/test_model_package.py`, `tests/docs_test.py`.
- 2026-11-28: review 20261128T192049Z-d21100d0 (4 must): the module docstring of
  `Bags/Permits.lean` names no consumer; `permits_iff` says that rows have decidable equality;
  the docstring of `rowBagDecEq` says what instance search chooses; this file gives the
  conditions of `arrange_rankLists`. Tests: `tests/test_model_package.py`, `tests/docs_test.py`.
- 2026-11-28: review 20261128T192436Z-b00dd63c: no findings.
- 2026-11-28: slice 2, the sublists of a length. `Bags.Bag.sublistsOfLength` gives no sublists
  of the rest of the list when the rest has too few rows: it skips each branch that leaves out a
  row that a sublist needs. `subBagsOf` asks for at most as many rows as the list has
  (`min n l.length`), so each of its branches ends in a sublist of the requested length, and it
  takes a number of steps that grows with the number of these sublists, before `eraseDups`
  removes the repeated bags, not with the number of all sublists:
  `LIMIT 20` on 40 equal rows still builds each sublist of 20 rows before it keeps one bag.
  `BagExamples.lean` decides that `LIMIT 40` on 40 rows has one result. Tests: `tests/test_model_package.py`,
  `tests/model_bag_axioms_test.py`, `tests/docs_test.py`.
- 2026-11-28: review 20261128T192808Z-1ce5c11c (2 must, 1 should): the docstring of
  `Bags.Bag.sublistsOfLength`, the comment of its example and this file say that the guard skips
  each branch without enough rows and that the cost grows with the sublists of the requested
  length, not with the number of results. Tests: `tests/test_model_package.py`,
  `tests/docs_test.py`.
- 2026-11-28: review 20261128T193014Z-13de1861 (2 must): the docstring of
  `Bags.Bag.sublistsOfLength` and this file say that each branch ends in a sublist only when the
  request is at most the length of the list, which `subBagsOf` makes sure of with
  `min n l.length`. Tests: `tests/test_model_package.py`, `tests/docs_test.py`.
- 2026-11-28: review 20261128T193219Z-b0f11b51: no findings.
- 2026-11-28: slice 2, ranked outputs. `Output.rows` carries one ranked result
  (`Bags.Ranked (List Value)`) and `Output.oneOf` two or more, each in canonical form; the
  helpers are `Output.bag`, `Output.ranked`, `Output.ordered`, `orderedResult`, `sampleRows`,
  `Output.listedResults` and `Output.ofResults`, which takes the canonical form of each result,
  removes duplicates and sorts the results by their samples. The equality of outputs compares
  the samples of bags of rows (`rowBagDecEq`). `Query.possibleResults` gives the tie groups of
  the records by the ORDER BY terms (`rankLists`), the window of OFFSET and LIMIT over the groups
  (`windowResults`) and the result row of each record; `tieGroups`, `choose`, `groupChoices`,
  `windowChoices` and `Resolved.normalForm` are deleted. The rows of a write with RETURNING are
  one bag. `Run.returnsResult` reads ranked results, `returnsLists` and `returnsBag` are helpers
  over it, and `returnsRows`, `Holds` and `Empty` read the bag of rows. `#eval` shows a group of
  one row as the row and a larger group in braces; the `outputJson` functions of the tests and
  the text of the checked SQL documentation blocks use the samples. The term of a bag in the
  counterexample replay holds the list that the compiled code keeps (ADR D4 and task item 6
  amended). `NativeOutput.fits` checks that one possible result permits the native rows.
  `CurrentOutputs.lean` and `check.py` of the experiment are deleted, and
  `Schema/Dispatch/PossibleResultsExamples.lean` has the model test of probe P0.
  `docs/semantic-subset.md`, `packages/belay/README.md` and `README.md` describe ranked results;
  the guide (`docs/guide/agents.md`) and the docstring of `Script.SameLastOn` say that the order
  of the rows inside a tie group does not count when two last outputs are compared. The SELECT
  source map names the window law `slice_sublist` of `SelectWindowRules.lean`, and the record of
  the query targets says that ADR 0034 removed `Queries/Evaluation/QueryOutputFacts.lean`.
- 2026-11-28: slice 2, `sql_select` on bags. The row rules `Query.mem_of_mem_possibleResults`
  and `Query.mem_possibleResults_plain` take a row of the bag of a result (`row ∈ result.toBag`),
  so a claim with `returnsRows` needs no list that the result permits; the rule
  `Bags.Ranked.exists_arrange_of_mem_toBag` is not a rule of `sql_select`. A membership premise
  of a rule takes only a membership hypothesis whose collection has the same type
  (`collectionTypesAgree`): Lean compares the collections before their types, and a bag of rows
  against the results of a query unfolded the evaluation of the query before the comparison
  failed. The check of A01 in `tests/surface_select_procedure_test.py` keeps the default
  budget.
- 2026-11-28: slice 2, order claims (D9, owner decision 4). Each test that claimed an order
  that SQLite does not promise (no ORDER BY, or rows with equal ORDER BY keys), with its
  restatement; no test is removed:
  - `ClaimsExpressionGrouping.lean` `numbers_of_a_term` (GROUP BY, ORDER BY 2, both counts 2):
    `.rows [["a",2],["b",2]]` becomes `Output.ranked` with one tie group, because SQLite does
    not promise "a" before "b".
  - `ClaimsViewTableInfo.lean` (`rows_follow_the_view`, `current_catalog`, `width_mismatch`):
    the rows of PRAGMA table_info in cid order become `Output.bag`, because the model gives
    them as one bag. The cid column still tells the rows apart.
  - `SqlDocCasesTyped.lean` `typed-one-set-is-not-two-sets`: UNION ALL without ORDER BY is one
    bag, so the expected message shows `[rows [{[1], [2]}]]`.
  - `SqlDocObservation.lean`: the check of the text of a block reads the row order, so its
    synthetic output is `Output.ordered`; the claim about one result set against two uses
    `Output.bag`.
  - `GuideRuns.lean` "Row order" (SELECT name FROM customers with and without the index): both
    runs give one bag, and the second literal is in the other order. With ORDER BY name and
    three tied rows of ada, the tied rows are one group in braces.
  - `RunExamples.lean` (names, the index, names): each SELECT gives one bag in braces, and the
    equality writes the two bags in different orders.
  - Equalities with two or more rows and no ORDER BY become `returnsBag`:
    `SelectJoinCases.lean` (atMostScript), `SelectOuterJoinCases.lean` (left, right and full
    join; the sentence on the normal-form order is gone), `SelectScalarCases.lean`
    (amountsScript), `SelectSourceCases.lean` (json_each, PRAGMA table_info),
    `SelectDistinctCases.lean`, `SelectExpressionCases.lean` (billing_witness),
    `SelectExtremumCases.lean` (deciding_row_contrast) and `SelectCardinalityCases.lean`
    (duplicate_witness).
  - Theorems `returnsResult (·.Perm rows)` over every result become `returnsLists (·.Perm rows)`
    (`SelectJoinCases`, `SelectOuterJoinCases`, `SelectCompoundCases`, `SelectDerivedCases`,
    `SelectExistsCases`, `SelectInCases`, `SelectScalarCases` and others), and the universal
    list properties of the SELECT tests become `returnsLists`.
  - Row counts `(·.length = n)` become `(·.toBag.card = n)`, because the length of ranked rows
    counts the groups: `SelectProjectionCases`, `SelectFilterCases`, `SelectCardinalityCases`,
    `SelectRunObservations`.
  - Where ORDER BY gives each row a different key, the order claim stays, as `Output.ordered` or
    `orderedResult`: `ClaimsViewDrop`, `RebuildAffinity`, `SelectGroupCases` (counts_witness),
    `SelectOrderCases`, `SelectParameterWindowCases`.
- 2026-11-28: slice 2, other test changes. `S6CheckPrograms.lean` sets `sql.checkBudget` to 20000,
  not 30000: the test needs a budget that runs out during the shrinking, and 30000 did not run out
  after the change to ranked outputs. `ExecutionBranches`, `ExecutionViewBranches`, `ExecutionViewChoices`,
  `ExecutionEquivalence` and `MigrationPatterns` set `exponentiation.threshold` to 2048, because
  their `rfl` steps evaluate the samples of bags with real numbers. In `CatalogOutputCases.lean`,
  `select_returns_empty` claims `result.toBag.card = 0`, not `rows = []`: this is weaker, because
  it does not say that the result has no groups, and is the same for a result in canonical form.
  Tests: the surface tests of the SELECT rules and automation, S6, claims, views, two states,
  replays, search, rebuild, SQL documentation, parser, guide, applications, executions,
  migrations and programs (`tests/surface_*_test.py`), `tests/guide_view_contract_test.py`,
  `tests/query_claims_theorems_test.py`, `tests/conformance_view_observation_test.py`,
  `tests/docs_test.py`, `tests/mutant_guards_test.py`, `tests/model_bag_axioms_test.py` and
  `tests/test_model_package.py`. The test of the README's example project in
  `tests/surface_rebuild_test.py` needs `git` for Lake's clone of `plausible`, which this
  environment cannot run; `just test-full` runs it.
- 2026-11-28: slice 2, what an application reads from an output (D6). `Output.Permits output
  list` says that the output is a result, or a choice of results, one of which permits the
  list, and it is decidable. `Output.Equivalent` says that two outputs are equal, or that each
  returns a result and the two permit the same lists. `OutputPermitsLaws.lean` proves that it is an
  equivalence relation, that equal outputs are equivalent, that two outputs of one ranked
  result each are equivalent exactly when their canonical forms are equal, and that two
  outputs can be equivalent and not equal. `OutputPermitsExamples.lean` checks the canonical
  form of `Output.ofResults`, `Permits`, the claims on bags and `Equivalent` on small outputs
  with `decide +kernel`. Tests: `tests/test_model_package.py`, `tests/model_bag_axioms_test.py`,
  `tests/docs_test.py`.
- 2026-11-29: review 20261128T235927Z-eafc59e3 (9 must, 4 should) of the ranked outputs.
  `Bags/ForallArrange.lean` decides a property of every list that a bag or a ranked result
  permits (`Bags.Bag.decidableForallArrange`, `Bags.Ranked.decidableForallArrange`), through the
  permutations of each group (`permutationsOf`), so `decide` checks `returnsLists` as ADR D7
  says. The README says that this suits only small groups. The examples of `returnsLists` in
  `OutputPermitsExamples.lean` use `decide +kernel`. The docstrings of `Output.ofResults_listed`,
  `Output.equivalent_rows_iff` and the constructor `rows` say only what the formulas say.
  `docs/semantic-subset.md` and the README say that the canonical form drops empty groups and
  splits a group of equal rows. The model docstrings of `PossibleOutput.lean` and
  `PossibleResultsLaws.lean` do not describe their consumers. `Output.beq` names each pair of
  different constructors. `canon_canon`, `toBag_canon` and `canon_eq_nil_iff` move to
  `Bags/CanonicalLaws.lean`, and the existence rules of a plain SELECT move to
  `SelectExistenceRules.lean`, so each file has fewer than 200 lines. The heading and the first
  paragraph of the ADR section on the model before the ADR say that it describes the model at the
  revision of the ADR, the source map names the current result laws, and
  the guide and `Script.SameLastOn` say that the order of the rows in a tie group does not
  count. Tests: `tests/test_model_package.py`, `tests/model_bag_axioms_test.py`,
  `tests/docs_test.py`, `tests/mutant_guards_test.py`, and the surface tests of the SELECT
  rules, claims, guide and derived columns. The test of the example project of the guide in
  `tests/surface_derived_column_test.py` runs Lake without `git`, which this environment needs for
  the clone of `plausible`; `just test-full` runs it.
- 2026-11-29: review 20261129T001941Z-878b5e19 (3 must, 1 should) of the decision of every
  permitted list. The module docstring of `RunResults.lean` says that `decide` checks each run
  observation, also `Run.returnsLists`, and `SelectRunObservations.lean` checks
  `Run.returnsLists` with `decide +kernel` with and without `ORDER BY`. The docstring of
  `Script.SameLastOn` lists what the comparison of two last outputs includes for each kind of
  output, also the number of changed rows, and the guide says it for rows, error codes and
  numbers of changed rows. The examples of
  `insertEverywhere` and `permutationsOf` are checked `{assert}` spans. The entry of the last
  review says what changed in the ADR section on the model before the ADR. Tests:
  `tests/surface_select_rules_test.py`, `tests/surface_guide_test.py`,
  `tests/guide_view_contract_test.py`, `tests/surface_claims_test.py`, `tests/docs_test.py`.
- 2026-11-29: review 20261129T003550Z-465fc667 (2 must, 1 should) of the run list claims.
  `test_run_observations` checks the axioms of `lists_observed`, so it expects seven reports.
  The docstring of `Script.SameLastOn` says that the actual last outputs are equal when neither
  script gives an output, or when both give an output and the two are equal. The entry of the
  last review says which kinds of output the guide covers. Tests:
  `tests/surface_select_rules_test.py`, `tests/docs_test.py`, `tests/surface_guide_test.py`.
- 2026-11-29: review 20261129T003940Z-d5113ad7: no findings. The point of the task file on the
  equality of outputs says that `Output` does not derive `DecidableEq` any more: `Output.beq`
  compares the outputs, because the kernel cannot reduce the derived instance for two equal bags
  with different lists of rows (amended 2026-11-29).
- 2026-11-29: slice 2 end checks, first runs. `just test-full` failed twice. In the first run,
  `tests/conformance_generation_test.py::test_stateful_modes[True]` reached the 120-second limit
  of its Lean compile while a build of the predictions ran in parallel. In the second run, alone,
  `tests/surface_layers_test.py` found that `RunResultsLaws.lean` of the surface imports
  `Belay.Sqlite.Model.Programs.Claims.OutputResultsLaws`, which is not a root of the model. It
  imports the root `Belay.Sqlite.Model` now. `just verdict` gives
  `/nix/store/xi20br1ksambjjzl08lcdrb16lfj75ab-belay-verdict`. The predictions
  (`/nix/store/z9cl04hfc5ikq09d0j2n0a5b3mfqdmy2-belay-predictions`) have the same files as at the
  start of slice 1 (`/nix/store/q1fpidfv8fjvz3piqbn2ndlb4zpfqjjz-belay-predictions`), and the
  slices change no file of the judge, the integrity lock or the corpora, so each verdict is the
  same as at the start. Tests: `tests/surface_layers_test.py`, `tests/surface_claims_test.py`,
  `tests/surface_select_rules_test.py`.
- 2026-11-29: review 20261129T012252Z-071b78da (1 must): the entry of the first end checks cites
  no local timing.
- 2026-11-29: slice 2 end checks at `071b78da`. `just test-full` passes
  (`/nix/store/y2c49rfvcsbn3942gwzbasafl3sx3ah5-belay-test-reports`). The verdict and the
  predictions of the entry before stay, because the fix of the import changes only a file of the
  surface package. The mutant test
  `tests/conformance_query_feature_mutants_test.py::test_every_possible_result_mutant_changes_a_verdict`
  and `tests/mutant_guards_test.py` ran by name.
- 2026-11-29: slice 2 ends at `d4d6ae20`; `main` is still at `73f2ad80`, so the rebase changes
  nothing. Code lines (scc 3.7.0, `Code`): packages 80,154 (model 61,988, surface 15,033,
  SQL text 1,945, conformance 1,054, documentation tools 134), tests 21,298, other maintained
  Lean code 572; total 102,024. From `main` (100,072: packages 78,290, tests 21,210, other 572),
  which is `1fb455ac` with #490 and without the experiment, the full scope grows by 1,952 lines:
  packages +1,864 (model +1,804, surface +48, conformance +12) and tests +88. Owner decision 5
  accepted about 770 to 1,020 lines and the change of the tests. Slice 1 adds 1,620 lines of
  packages; slice 2 deletes the replaced code but adds `Output.Permits`, `Output.Equivalent`,
  the decision of claims on every list, the restated result laws and `RowOrder.lean`, so it
  adds 244 lines. The bag laws that no other declaration uses have about 126 code lines. The
  record in the simplification goal waits for the owner's decision on the increase.
- 2026-11-29: owner decision on the import test (the fix loop of the import reader had four
  review rounds with must findings): the pinned compiler reads the imports. The kernel test
  `tests/model_bag_imports_test.py` runs `lean --deps` on each file of `Bags/` with the built
  model on the search path. `lean --deps` prints the compiled file of each import, and of the
  implicit import of `Init` two times before the explicit imports; the test maps each file to its
  module below the search roots and allows only `Init`, its modules and the modules of `Bags/`.
  The reader `tests/lean_imports.py` and its tests are deleted, and the root closure of
  `tests/test_model_package.py` reads the import lines as before slice 1. The test is in the
  `model` suite of `tests/nix_suites.json`. Review 20261128T184937Z-4ffa1770 (3 must, 1
  should): the findings on the reader go with the reader, and this entry says what `lean --deps`
  prints. Tests: `tests/model_bag_imports_test.py`, `tests/test_model_package.py`,
  `tests/test_test_ownership.py`, `tests/test_ci_scope.py`.
- 2026-11-29: review 20261129T062249Z-b127f23d (3 must) of the import test. The source tree of
  the Nix `model` suite has no files of `Bags/`, so the test reads them in the built model
  package of the runtime, which keeps its sources. A part of a module name can contain a dot:
  `lean --deps` prints `Belay/Sqlite/Model/Bags.Other.olean` for
  `import Belay.Sqlite.Model.«Bags.Other»`, so the test compares the path parts with the parts
  of the bag module and of the prelude, and a unit test rejects that file and `Init.Extra`.
  Rejected: the finding that the root closure of `tests/test_model_package.py` must ask the
  compiler. The owner decided on 2026-11-29 that it reads the import lines as on `main`; the file
  is the same as on `main`. Tests: `tests/model_bag_imports_test.py`,
  `tests/test_model_package.py`, `tests/test_test_ownership.py`, `tests/test_ci_scope.py`.
- 2026-11-29: review 20261129T062539Z-4469b0c4 (1 should): when the bag module has no files in
  the runtime, the message tells the user to check that the runtime root contains the built model
  package with its sources. Tests: `tests/model_bag_imports_test.py`.
- 2026-11-29: the slice 2 commits are rebased onto the fix of the import test of slice 1. The
  status file of each rebased commit has the three entries of the fix at its end. The rebase
  changes no Lean file, so the line counts of the entry of the slice 2 end stay: a count after
  the rebase gives the same code lines for each file. Owner decision on the line budget
  (2026-11-29): the owner accepted the measured increase of 1,952 lines. ADR 0034 (D10 and owner
  decision 5) records it, and the simplification goal has a milestone row for change
  `pmvpzukutqxx`. Tests: `tests/docs_test.py` (the links of the documentation).
- 2026-11-29: review 20261129T063558Z-cab9e16b (1 must, 1 should) of the record of the line
  increase. The amendment of D10 names `73f2ad80` as the base revision of the slices and change
  `yvkuuqvrywwp` as the end of slice 2. It says that slice 2 adds 244 lines of packages and 88
  lines of tests and deletes the last 21 lines of the experiment, so the full scope grows by 311
  lines in slice 2 (101,713 at `4ffa1770` to 102,024). Tests: `tests/docs_test.py`.
- 2026-11-29: checks of the end of the task at `d380db59`, after `just dev-build`. `just test-full`
  passes (`/nix/store/gbqhq9f7zhij36hxpnnsk5zkdb2yxhc7-belay-test-reports`); its `model` suite
  runs the three tests of `tests/model_bag_imports_test.py`, and the kernel test passes there.
  `just verdict` gives `/nix/store/xi20br1ksambjjzl08lcdrb16lfj75ab-belay-verdict`, the verdict
  of the slice 2 end, because the rebase changes no Lean file. `just test-nix` passes (99 tests),
  and `just test-scheduled-checks` passes (53 tests,
  `/nix/store/08dv5m1lxw40f3r7sv15k9y6ji9m8m2c-belay-scheduled-check-reports`). The task and this
  file are DONE. The review records of `d380db59` come with this entry.
- 2026-11-29: review 20261129T065421Z-25cc2ca5 (1 must): the header named a stacked pull request
  that was not open yet. The implementation pull request is now #492, with the base
  `adr-0034-bag-results` of #491, in the stack 493. No tests: the commit changes only this file
  and the review records.
- 2026-11-29: review 20261129T065545Z-22f6dc66 (1 should): the entry before says that the commit
  also changes the review records.
