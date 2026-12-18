# ADR 0036 Phase 3a PR 7. Execution

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.1, D3, D4 through D6 and the Phase 3a PR boundaries apply.

## Observable behavior

For the same initial connection, SQL statements, clock assignment,
parameter lists and profile, Belay resolves the same scripts, accepts
the same executions and produces the same outputs. This includes
successful and failing statements, the database visible inside a
transaction, pending transactions, counter values, error positions
and alternatives when the model allows more than one result.

Belay.Sqlite.Model.Execution.Exec supplies the state transitions,
dispatch, output and script computations. Belay.Sqlite.Model.Execution
also supplies the execution laws, step rules, conformance claims and
frame proofs. Existing clients retain declaration names, types,
computations, proof statements and axiom dependencies.

## Verification

- Compiler imports and compiled declaration dependencies establish D4.2.
  The classifier has no import of the former Programs.Scripts.SqlCounted
  proof module. Every source theorem in its executable dependencies
  satisfies the reachability rule, including private proofs and instances.
- The D6.2 preservation manifest compares the complete model and model
  examples with the Mutation baseline. No existing law disappears.
- Lake shake, package ownership, concept DAG, public documentation,
  finder isolation and example import checks cover the new modules.
- Model and surface examples exercise script resolution, statement
  alternatives, transaction control, counter reads, clocks and outputs.
  The full suite, Nix host checks and scheduled checks pass. The judge
  agrees with the frozen corpora. Each affected mutant test, selected
  by name, still distinguishes its changed rule.

## Boundaries that need care

The baseline has both Shared/Execution/SqlCounted.lean, which computes
the counter transition, and Programs/Scripts/SqlCounted.lean, which
proves laws about it. Programs/Scripts/SqlAdvance.lean uses both the
transition and its laws. Shared/Execution/Output.lean uses an equality
proof to supply a decision procedure. The registration of step_rule
has the narrow Lean import exception in ADR 0006. Codec and the
transport of SQL syntax belong to PR 8. Phase 3b owns consolidation.
