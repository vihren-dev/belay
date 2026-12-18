# ADR 0036 Phase 3a PR 6. Mutation status

Created 2026-12-18. IN PROGRESS.

See the [task](20261218-adr36-phase3a-mutation.task.md) and
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.1, D3, D4 through D6. The baseline is the completed Query PR.

The sources under packages/belay-sqlite-model/Belay/Sqlite/Model
include Schema/Writes/UpsertRun.lean, Schema/Columns/Database.lean,
Schema/ForeignKeys/ForeignKeyPhases.lean and Schema/Triggers/TriggerRun.lean.

## Progress

- 2026-12-18. Recorded the write and schema behavior, the boundary
  with Query and Execution, and the verification criteria. The
  initial checks cover the task links and the source paths.
