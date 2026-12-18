# ADR 0036 Phase 3a PR 7. Execution status

Created 2026-12-18. IN PROGRESS.

See the [task](20261218-adr36-phase3a-execution.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.1, D3, D4 through D6, and the
[Mutation baseline](20261218-adr36-phase3a-mutation.status.md).

## Progress

- Traced classifier imports through Programs/Scripts/SqlAdvance,
  Programs/Clock/SqlExecution, Schema/Dispatch/StatementStep and
  Shared/Execution/SqlState. Programs/Scripts/SqlCounted supplies
  transition proofs, while Shared/Execution/SqlCounted computes the
  transition. Executable output equality depends on its correctness
  proof in Shared/Execution/Output.

### Executable owners

Moved the classifier's statement and script computations into
Execution/State and Execution/Dispatch. Execution.Exec exports the
executable modules. Execution also exports their separated laws.
Output equality still uses its correctness theorem. A catalog
projection law for KeyState supports the foreign key proofs.
The compiler import check found no law modules under Execution.Exec
or Classify. The resolved statement output now lives with dispatch
so the verifier can observe views without the script proofs.

Updated the shadow mutation sources and the instrumentation tool.
The latter observes transitions after counters are applied and reads
the statement and error constructors from their defining modules.
The retained transaction failure and shadow mutation tests passed.
A separate instrumented build reproduced the ordinary answers on
the retained fixtures. Source checks found each mutation anchor once.

The focused Model and Codec builds, Lake shake on the Execution
modules, the import and documentation tests and just dev-build passed.
The local model fingerprint comparison retained every inherited record
and found only the KeyState projection theorem. The final Nix check
will include the examples and the remaining law moves.
