# ADR 0036 Phase 3a PR 5. Query

Created 2026-12-17. IN PROGRESS.
[Task and tests](20261217-adr36-phase3a-query.task.md).
[ADR](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
[Resolution](20261217-adr36-phase3a-resolution.status.md).

- 2026-12-17. Located the evaluation roots in Queries/Evaluation/QueryResults,
  Queries/Steps/BlockRelation and Schema/Dispatch/NestedDispatch. The
  read-only pragmas start in Schema/Rows/IntegrityCheck and ForeignKeyCheck.
  Schema/Dispatch/QueryReadiness imports Shared/Execution/Execution for the
  error type. Model/Finders imports the decoders and searchers directly.
  The preservation baseline depends on the final Resolution revision.
