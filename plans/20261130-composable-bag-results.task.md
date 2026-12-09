# Query meaning composed over bags (ADR 0035)

Created 2026-11-30. Status: OPEN.
Specification: [ADR 0035](../docs/adr/adr-0035-composable-bag-results.md), accepted by the owner
on 2026-11-30. Evidence: the experiment `experiments/realizable-results/` (issue 496), the
record [membership-check-composability](../docs/records/membership-check-composability.md) and
the experiment `experiments/membership-check/`.
Status file: [20261130-composable-bag-results.status.md](20261130-composable-bag-results.status.md).

The task has the slices 1 to 4 of ADR 0035, D11. Slice 5 is not part of the task: the owner
decides it after slice 4. The ADR is the specification. This file says what is true at the end
of each slice, names the tests, and gives the points that an implementer must know. Where this
file and the ADR differ, the ADR applies, and the difference is an error of this file.

## What is true when slice 1 is done

1. **The bag module.** `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/` has the additions
   of D3: `Bag.flatMap`, `Bag.traverse`, `Bag.groupBy` with its laws under an equivalence,
   `ND.Certain`, the inclusion of two `ND` values with a monotonic `bind`, and the sample
   lemmas. `Bag.pick` and emptiness get a name only if a proof of the slice needs it. The module
   gets no new enumeration and no relation between an `ND` value and a list. Its files still
   import only the Lean core library and other files of the directory.
2. **The generic module.** A new directory
   `packages/belay-sqlite-model/Belay/Sqlite/Model/Certificates/` has what D8 lists: the
   interface of a step that chooses with the one law of D1, the optional certainty test with
   its law, the type of a finder as a separate structure without a law, the four combinators
   with their theorems, the Level 1 check with its law, and the composition of finders with the
   bounded search. It has no SQL types. Its files import only `Init`, files of `Bags/` and
   files of the directory.
3. **Each statement in its general form.** Each new definition and theorem is stated for every
   step, input type and choice type for which it holds, not for the steps of the examples.
4. **Documentation of the code.** The docstrings follow `CLAUDE.md`: Verso format with checked
   references, a plain-words statement for each proposition, and a proof sketch for each
   library theorem that other proofs use.
5. **No other change.** Besides the two directories, the model package changes only where it
   registers the new modules (`lakefile.toml`, the root module). The predictions and the verdict
   of each corpus are the same as at the start of the slice.

## What is true when slices 2, 3 and 4 are done

Each slice has the content of its row in the table of D11 and shows what D12 says for it. The
rule "What the meaning covers at a slice" of D11 holds at each commit: a query with a construct
of a later slice keeps its evaluator, flags and output.

- **Slice 2.** For one block without a subquery: the meaning, the certificate arguments of the
  list evaluator, the theorems Sound, Complete and Sample, the listing law, `Output.permitted`
  with the program rule (p2), the certainty tests, Level 1 and the finders, the readiness check
  of D6, the restated bridge laws with the tactic of D9, the `sql_select` rules, and the proof
  of the exact `sum` test for inputs of which each one that is not NULL converts through
  `Value.sumInput?` to an integer in the signed 64-bit range. The slice writes the list of
  each claim and test that changes under D9, with its restatement over the meaning, into the
  findings, and records the measured capability losses in
  `docs/development/lean-simplification-goal.md`.
- **Slice 3.** Derived sources, CTEs, views and compound terms. The nested LIMIT of issue 309
  is modeled. A run of the outer query gets the error of a failing derived source where the
  outer query reaches the source (D6), stated as a law of the run.
- **Slice 4.** Expression subqueries with the certificate table of P7. The write paths of D5
  refuse what they refuse at the start. `experiments/realizable-results/lean/` is deleted, and
  the findings give the last revision that builds it.

## Test suite

- **Cadence** (`CLAUDE.md`, "Checks and their cadence"). Each edit of `packages/`:
  `just dev-build`, and `just dev-verdict` when the edit can change a prediction. Each commit:
  the tests that touch the change, then `just review`. Slice end, after the review of its last
  commit: `just test-full` and `just verdict`, and the mutant tests that the slice changes, by name.
  Task end: `just test-nix` and `just test-scheduled-checks`, once.
- **Modules** (slice 1). `just dev-build` builds with `--wfail`, so a `sorry` fails. A Python
  test like `tests/model_bag_imports_test.py` checks the imports of `Certificates/` with
  `lean --deps`: only the prelude, the bag module and the directory. The axiom test of the bag
  module (`tests/model_bag_axioms_test.py`) also names the main theorems of the slice. Lean
  examples, decided with `decide +kernel`, show each new operation, each combinator on steps of the
  examples, Level 1, and the bounded search with a search that stops at its limit. Each Python test
  has a timeout.
- **End-to-end** (named here, landed with their slice):
  - slice 2: the kernel examples of D12, among them `group_concat` over a tie (issue 494
    within one block), a proof that a result is not permitted, and a program proof that
    continues after a query with `Output.permitted` (rule (p2), with the tactic);
  - slice 3: the nested LIMIT of issue 309 as an authored case and as a kernel example in which
    Level 1 accepts SQLite's `1, 2`; an ORDER BY in a derived source with an outer
    `group_concat` (issue 494); the failing derived source with a limit of 1 and of 0;
  - slice 4: a scalar and an `IN` subquery over a tie, correlated and uncorrelated.
- **Conformance.** Authored cases, recorded from native SQLite, cover each newly modeled shape,
  each with a timeout. The mutants of `conformance/possible_result_mutants.py` are still
  killed; run the touched ones by name. A verdict changes only as D12 says.

## Points to know

- **Two pull requests** (ADR 0011, D10). The authored cases, their claims and the new
  `integrity/judge.lock.json` are the first pull request. The model work is the second and
  does not change the lock. Both are opened when the task ends. Until then the work is local
  commits, and a local result is not evidence. Exception for slices 2, 3 and 4 (owner
  decisions of 2026-12-06 and 2026-12-08): the model work is the first pull request, and
  the judge pull request is stacked on it. For slice 2 the authored cases and their test
  are in the model pull request, and corpus 59, its claims, its writer and the lock are in
  the judge pull request. For slices 3 and 4 the cases, claims and lock are in the judge
  pull request.
- **The sample must not move.** The default certificate gives the rows of `Query.results`
  today. The runner predicts with the sample, so a changed default changes a prediction.
- **The list functions get the certificate as an argument.** No second evaluator exists (D1).
  `Aggregate.eval`, `Aggregate.fails` (`Queries/Evaluation/QueryEval.lean`) and
  `Aggregate.decidingRow` (`GroupRow.lean`) are each one `match`; at the end one definition
  gives the value of each arm, and the step of a call runs the evaluator (D8).
- **A block is one composed step.** The meaning, the run, `Valid`, the default and the finders
  of a block come from one composition (D8). Slice 2 keeps a separate definition only for a
  clause that the combinators do not carry, and writes the reason into the findings.
- **A missing run is not zero rows.** `Query.source` (`Schema/Dispatch/QueryFunctions.lean`)
  gives `none` for a failing derived source; `run c` is read only for a certificate that does
  not fail (D1, D6).
- **A compound builds its records after the combination** (`Query.compoundRecords`), so the
  sort values of its inputs do not reach its ORDER BY (D4).
- **Readiness.** `runStatement` requires `subqueriesPlain`
  (`Queries/Evaluation/StatementClock.lean`), which is false for a derived query with a
  fallible call. The check of D6 can replace a modeled sample result with `Output.unmodeled`.
- **`Value.sumInput?` accepts each Lean integer.** The exact `sum` test needs the premise that
  each converted integer is in the signed 64-bit range, and the model shows that premise where it
  uses the test.
- **Programs.** Slice 2 makes `Model.Output.choosesResults` true for `.permitted`, which
  it adds, and the equal-step
  premise of (p2) reads the predicates of permitted outputs. `ranScriptStep`
  (`Programs/Scripts/ScriptRun.lean`) and the migration laws of
  `packages/belay/Belay/Sqlite/Programs/Reasoning/` read outputs.
- **Line counts.** The guesses of D13 are not a limit. Record the counts at each slice end. A
  count above a guess does not stop a slice. The slice stops for an owner decision, as D6 and D10
  require, if the readiness check newly refuses a statement that had a prediction and whose
  failure does not depend on a choice, or if a newly modeled corpus statement gives `DISAGREE`.
- **Size of slice 2** (survey of 2026-11-30). `Query.results` has about 35 files that use it and
  `Query.fails` about 50; the certificate arguments change their proofs. The survey expected
  Boolean checks in place of the decidable instances of `OutputChoice`, with changes in about
  70 files that use `decide` on a check. D9 keeps the instances, so these files keep their
  proofs; the compiled checks are an addition.
- **Mutants read exact lines.** `conformance/possible_result_mutants.py` matches lines of
  `PossibleResults.lean` and `Bags/WindowResults.lean`. A change of such a line changes the mutant
  in the same commit.
- **`possibleOutput` keeps its type** (`Programs/Scripts/PossibleOutput.lean`):
  `NativeOutput.fits` of the conformance package reads it.
- **Files.** Each file stays below 200 lines. A finder is in its own sibling file, so no file
  of laws imports a finder. No `native_decide`. Guide examples stay in `tests/surface`.
- **No compatibility path** (`CLAUDE.md`, "Replaced code"). A flag or helper that a slice
  replaces goes in that slice, on the queries that the slice covers.
