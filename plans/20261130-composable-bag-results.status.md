# Status: query meaning composed over bags

Created 2026-11-30.
Task: [20261130-composable-bag-results.task.md](20261130-composable-bag-results.task.md).
Specification: [ADR 0035](../docs/adr/adr-0035-composable-bag-results.md). Status: OPEN, slice 1
not started.

Relevant sources: `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/` (the bag module),
`packages/belay-sqlite-model/Belay/Sqlite/Model/Certificates/` (new in slice 1),
`packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Evaluation/`,
`packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/Output.lean`,
`tests/model_bag_imports_test.py`, `experiments/realizable-results/lean/`,
`experiments/membership-check/`.

## Progress

- 2026-11-30: the owner accepted ADR 0035. Two outcomes differ from the recommended options:
  the line guesses are no limit and do not stop the work (decision 6), and the capability score
  does not gate the ADR, with the losses of D13 accepted (decision 13, option (d)). Task and
  status files.
