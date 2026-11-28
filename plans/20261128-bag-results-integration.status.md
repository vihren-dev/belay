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
