# Integration of query results as bags (ADR 0034)

Created 2026-11-28. Status: DONE (2026-11-29).
Specification: [ADR 0034](../docs/adr/adr-0034-bag-results.md), accepted on 2026-11-28 with the
recommended option of each owner decision. Evidence: the
[experiment findings](../experiments/bag-results/README.md) and the
[integration survey](../docs/records/bag-results-integration-survey.md).
Status file:
[20261128-bag-results-integration.status.md](20261128-bag-results-integration.status.md).

The task has the two slices of ADR 0034, D8. Slice 1 adds the bag module to the model package.
Slice 2 makes the outputs of the model ranked results and changes all their callers.

## What is true when slice 1 is done

1. **The module.** `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/` has the definitions
   and laws of the prototype `experiments/bag-results/Bags/`, without `Select.lean` and
   `Examples.lean`, in the namespace `Belay.Sqlite.Model.Bags` (D2, D3). Its files import only
   the Lean core library and other files of the directory. The model's core library builds them.
2. **Enumerations.** Each choice of the module that the model computes has a function on lists
   and a law that connects it with the meaning (D3):
   - `rankLists le l`, the tie groups of `l` by `le` as lists, with
     `rank le (Bag.ofList l) = pure ((rankLists le l).map Bag.ofList)` for a total and
     transitive `le`;
   - `subBagsOf n l`, with `c ∈ subBagsOf n l ↔ (Bag.ofList l).take n c`;
   - an enumeration of the window over ranked rows whose groups are lists, for the integer
     LIMIT and OFFSET of SQLite, with a membership law against the window of the module;
   - an enumeration of the rows that `distinct` can keep, with a membership law.
3. **The sample.** `SortOrder`, `Bag.sample`, `sample_eq_iff` and `Bag.decEqBySample` are in the
   module, with the insertion sort and its laws (D3, D4). The docstring of `Bag.sample` says that
   the sample is not an order that SQLite promises, and that a claim about it is about the
   sorted rows.
4. **Documentation of the code.** The docstrings follow the rules of `CLAUDE.md`: Verso format
   with checked references, a plain-words statement for each proposition, and a proof sketch
   for each library theorem that other proofs use.
5. **The experiment.** `experiments/bag-results/Bags/` is deleted. The findings give the last
   revision at which `nix-build experiments/bag-results/default.nix` audits the prototype. The
   experiment's build compiles `CurrentOutputs.lean`, runs the probes and measures the kernel
   cost.
6. **No other change.** Besides the module, the model package changes only where it registers
   the new modules: their entries in `lakefile.toml` and their imports in the root module
   `Belay/Sqlite/Model.lean`. No other code of the packages changes. The predictions
   (`nix-build integrity/judge.nix -A predictions`) are the same as at the start of the slice,
   and so is the verdict of each corpus.

## What is true when slice 2 is done

1. **Outputs.** `Output.rows` carries one ranked result (`Ranked (List Value)`) and
   `Output.oneOf` two or more, each in canonical form (D5). `Output` has decidable equality,
   and the instance for bags of rows compares samples by the order of `Resolved.compareRows`
   (D4). `Output.ofResults` takes the canonical form of each result, removes duplicates and
   sorts the results by their samples, group by group.
2. **The results of a query.** `Query.possibleResults` gives ranked results: the tie groups of
   the records by the ORDER BY terms (`rankLists`), the window of OFFSET and LIMIT over these
   groups, and the result row of each record (D5). The model proves that its list holds the
   ranked results of the meaning of D1 for these steps. `tieGroups`, `choose`,
   `groupChoices`, `windowChoices` and the use of `normalForm` for results are gone. The
   prediction for the judge is still the list of the evaluator (`Query.results`).
3. **RETURNING.** The rows of a write with RETURNING are one bag in canonical form (D5).
4. **What an application reads.** `Output.Permits` and `Output.Equivalent` exist with the laws
   of D6, and equal outputs are equivalent.
5. **Claims.** `Output.returnsResult` reads ranked results and is decidable when its property
   is. `returnsLists` and `returnsBag` are helpers over it. `returnsRows`, `Holds` and `Empty`
   read the bag of rows. `query` gives the groups of the first result in the order of
   `Output.ofResults`, each group as its sample. `single`, `OutputChoice`, `Succeeds`, the
   bridges from `possibleResults` to claims, `sql_select` and `sql_run` work with ranked
   results (D7).
6. **Display.** `#eval` display, the `outputJson` functions of the tests and the text of each
   choice in checked SQL documentation blocks show the sample of each group (D4). The term of a
   bag in the counterexample replay (`ToExpr`) holds the list that the compiled code keeps for
   the bag, which the kernel check by `Eq.refl` needs (D4, amended 2026-11-28).
7. **Conformance.** When the model gives possible results (`some results`),
   `NativeOutput.fits` checks that the native rows are a list that one of them permits (D5).
   When it gives none (`none`, for example for a write), the check passes, as today.
8. **One sort.** The model's copy of the insertion sort and its laws is gone. The model uses
   the module's sort (D3).
9. **Order claims.** Each test that claimed an order of the rows of a result without ORDER BY
   is restated on bags or removed. The status file lists each one with its restatement or the
   reason for its removal (D9, owner decision 4).
10. **The experiment.** `CurrentOutputs.lean` is deleted. A model test of the three queries of
    probe P0 shows that the query without ORDER BY and the query with the tied `ORDER BY p`
    give equal outputs, one group `{ada, bob}`, and that the query with `ORDER BY name` gives
    two groups (D9). The experiment's build keeps the probes and the kernel cost.
11. **Documentation.** `docs/semantic-subset.md`, `packages/belay/README.md`, the guide and the
    README examples describe ranked results and show them as the model gives them, in the same
    commits as the code that they describe.
12. **Predictions and verdicts.** The predictions (`nix-build integrity/judge.nix -A
    predictions`) are the same as at the start of the slice. The verdict of each corpus is the
    same too. The second check does not replace the first: the judge accepts other orders of
    the rows of a tie group, so a changed prediction can keep its verdict.

## Line counts

Each slice records at its start and end revisions the code lines with the counter of the
simplification goal (scc 3.7.0, the `Code` field): the full scope of the goal, and the
packages, the tests and the other maintained Lean code separately (D9). The end of slice 2
records the net change and the capability effects in the
[simplification goal](../docs/development/lean-simplification-goal.md) (D10).

## Test suite

- **Cadence** (`CLAUDE.md`, "Checks and their cadence"). Each edit of `packages/`:
  `just dev-build`, and `just dev-verdict` when the edit can change a prediction. Each commit:
  the tests that touch the change, then `just review`; a commit that changes only status files
  or review records needs no review.
- **Module.** `just dev-build` builds the module with `--wfail`, so a `sorry` fails it. A test
  prints the axioms of the main theorems of the module (`#print axioms`). It fails when a
  reported axiom is not `propext`, `Classical.choice` or `Quot.sound` (the allowlist of
  `experiments/bag-results/check.py`), or when a requested theorem, checked by its name, has
  no report. A Python
  test in `tests/` fails when a file of `Bags/` imports a module outside the Lean core library
  and the directory. `tests/test_model_package.py` checks that the root module of the model
  imports each module of the core library. Lean tests of the
  module decide small examples with `decide +kernel`: the enumerations against literal bags,
  and the equality of bags through samples.
- **Outputs.** The model test of P0 (slice 2, item 10). Tests of `Output.ofResults` for
  canonical forms, duplicates and the order of results; of `returnsLists`, `returnsBag` and
  `returnsResult` on rows and choices; of `Output.Permits` and `Output.Equivalent`, including
  two outputs that are equivalent and not equal (D6).
- **Conformance.** A test of `NativeOutput.fits` with a native list in a different order of a
  tie group, and with a list that no possible result permits. The mutants of
  `conformance/possible_result_mutants.py` apply to the new code, and each one still fails its
  target case. Run them by name.
- **Slice end.** `just test-full`, `just verdict`, and the mutant tests of the mutant tables that
  the slice changes.
- **Task end.** `just test-nix` and `just test-scheduled-checks`, once.

## Points to know

- `Output` has decidable equality, which `decide` evaluates in the kernel. So the order of rows
  for the sample, with its proofs of totality, transitivity and antisymmetry, must come before
  `Shared/Execution/Output.lean`. At the start of the task, `Output` derives `DecidableEq`, and
  these proofs are in `Queries/Evaluation/NormalFormLaws.lean`, which imports much more. A
  derived instance moves the proof that two arguments are equal into its result, and the kernel
  cannot reduce that step for two equal bags with different lists of rows, so the instance of
  `Output` decides through a Boolean comparison of the outputs (amended 2026-11-29).
- The module also has an instance of decidable equality for every bag whose rows have
  decidable equality; it compares two lists of the bags with `List.isPerm`. The model's
  instance for bags of rows must win. In the benchmark of the findings, the decision by
  `List.decidablePerm`, which evaluates `List.isPerm`, through `Quotient.decidableEq` took about
  1.3 times as long as the decision through samples for 100 rows, and 1.4 times for 200 rows. The prototype's own instance has no separate
  timing.
- A ranked result in canonical form has no empty group, and a group whose rows are all equal
  is split into groups of one row. So a literal expectation such as one bag of two equal rows
  is not canonical, and a test that compares an output with a literal must use the canonical
  form.
- `Query.uniqueRecords` gives each result row with its sort keys. The keys can be absent from
  the result rows, so the ranking starts from the records, not from `Query.results`, and maps
  each record to its row after the window. `compareSort_transCmp` gives the total and
  transitive order that `rank` and `rankLists` need.
- The judge reads the prediction (`StatementOutput`), not `Output`. The prediction must not
  change, and the judge and the corpora must not change (ADR 0011).
- `conformance/possible_result_mutants.py` changes the text of
  `Queries/Evaluation/PossibleResults.lean` by exact lines, and its `GUARDS` name declarations
  that `conformance.mutant_guards` checks.
- `Programs/Scripts/StatementExecution.lean` makes one execution for each result of a choice.
- `sql_select` (`packages/belay/Belay/Sqlite/Queries/Automation/`) works on facts of the form
  `result ∈ Query.possibleResults …`, and the laws of `Queries/Evaluation/Select*Rules.lean`
  state facts about each result as a list (sublist, permutation, sorted). These laws must state
  the same facts about ranked results.
- Six Lean test files under `tests/surface/` copy one `outputJson` function, and Python tests
  compare its `rows` with native rows.
- The counterexample replay writes outputs as Lean terms (`ToExpr`), so a bag needs a term:
  `Bag.ofList` of the list that the compiled code keeps for the bag. A term of the sample fails
  the kernel check by `Eq.refl` when the kept list is in another order.
- The main line merges other work into the files that slice 2 changes. Rebase the slice onto
  `main` before its pull request, and measure the line counts at the rebased revisions.
- The project keeps no compatibility path (`CLAUDE.md`, "Replaced code"): the old list outputs,
  their helpers and their laws go in the slice that replaces them.
