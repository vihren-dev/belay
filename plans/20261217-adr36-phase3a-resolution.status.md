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
- 2026-12-17. The task review raised no findings. The source import graph
  for resolver definitions reaches query evaluation via QueryRun and
  write operations via RowUpdate. Do not equate that file graph with
  the required definitions. For example, Query.expressions is used in
  preparation, while Query.compoundRun evaluates a compound query.
  Check the declaration references against the PR 3 graph before
  settling the mixed-file boundaries.
- 2026-12-17. SourceKind and the traced_drop and traced_arms registrations
  now belong to Resolution. Scope and Traced import them there.
  RegisterCommand supplies the command and its compile-time registration
  code. The ordinary and meta imports keep the single Lean dependency
  allowed by ADR 0006. Lake shake would otherwise substitute two other
  Lean modules for the meta import. The checks cover the concept graph,
  model roots, ownership, imports and the packages that use traced_arms.
