# Status: integration of query results as bags

Created 2026-11-28.
Task: [20261128-bag-results-integration.task.md](20261128-bag-results-integration.task.md).
Specification: [ADR 0034](../docs/adr/adr-0034-bag-results.md). Status: OPEN. Slice 1: the
module is in place; the fix of the findings of review 20261128T184937Z-4ffa1770 (the reader of
Lean imports) waits for an owner decision, and the end checks of the slice (`just test-full`,
`just verdict`) are not run yet. Slice 2: in progress, in a second workspace.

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
