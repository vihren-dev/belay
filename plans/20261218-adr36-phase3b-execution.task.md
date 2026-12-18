# ADR 0036 Phase 3b. Execution

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

Given the same connection, script, parameters, clocks and profile,
execution produces the same permitted outputs, counter values,
catalog changes, error positions and transaction states. Statement
dispatch and the script runner remain usable through Execution.Exec.
The public model exposes the same laws for script proofs.

Related declarations share namespace blocks. Every file contains
at most 350 code lines in scc 3.7.0. No module exists solely to
forward an old import.

## Evidence

D6.2 fingerprints against Mutation check declaration names, types,
bodies, visibility and axiom dependencies. Lake shake, the import
checks and the classifier audit check dependency boundaries.
Kernel examples and conformance tests exercise statement dispatch,
transaction recovery, counters, frame properties and error handling.
Full tests and the verdict check integration.

## Constraints

Register step_rule before any proof uses it. Keep the public
signature of PlainDeleteCoverage.inProjection and the visibility
of its private projection. Connection refers to the SQL runner,
which uses the earlier SQL state. Grouping those state definitions
together can create an import cycle.
