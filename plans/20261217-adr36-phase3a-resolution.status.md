# ADR 0036 Phase 3a PR 4. Resolution

Created 2026-12-17. IN PROGRESS.
[Task and tests](20261217-adr36-phase3a-resolution.task.md).
[ADR](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
[Parent work](20261217-adr36-phase3a-forms-catalog-expressions.status.md).

- 2026-12-17. Located the preparation boundary at
  Schema/Dispatch/ResolveStatement, Shared/Resolved/ResolveState,
  Queries/Preparation/Assignments and Schema/Triggers/TriggerPrograms.
  The only direct importer of Queries/Preparation/ConditionalCreation is
  Schema/Ddl/ConditionalCreation. Its two case proofs use noOpOr_ok.
  The executable name checks do not need that theorem.
  The preservation baseline depends on the final PR 3 revision.
