# ADR 0036 Phase 3b. Execution status

Created 2026-12-18. IN PROGRESS.

See the [task](20261218-adr36-phase3b-execution.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Mutation](20261218-adr36-phase3b-mutation.status.md).

## Progress

Checked candidate State groups against the Execution import graph.
Kept Connection apart from SqlState to avoid a cycle through
the script transitions in ScriptExecution.

Combined 277 modules into 110 files. Exec and StepRuleAttr remain
separate. BodyConformanceLaws contains the proofs and all four
axiom reports, so the kernel test compiles that file once. The
structural consumer imports this same module. The grouping keeps
compiler attribute imports out of the consumer's dependencies.

## Local development notes

ExecutionCountersLaws is the largest group at 289 code lines under
scc 3.7.0. Local checks cover the Execution build, Lake shake,
the concept graph, package imports, model examples and source links.
The module guide names scriptClock as a literal because its
declaration comes after the guide.

## Preservation

The [manifest](adr36-phase3b-execution-preservation.json) records
the Mutation tip at `b8a4b4d2`. Nix preserved all 15,236 model and
example declarations without exceptions. The Nix documentation
inventory checked all 7,762 authored entries. The dependency
report loaded all 853 selected modules.
