# Status: integration of query results as bags

Created 2026-11-28.
Task: [20261128-bag-results-integration.task.md](20261128-bag-results-integration.task.md).
Specification: [ADR 0034](../docs/adr/adr-0034-bag-results.md). Status: OPEN, slice 1.

Relevant sources: `experiments/bag-results/Bags/` (the prototype),
`packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/Output.lean`,
`packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/PossibleResults.lean`,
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
