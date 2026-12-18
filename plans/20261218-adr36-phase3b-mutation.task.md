# ADR 0036 Phase 3b. Mutation

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

For the same statement and database, writes and schema changes
produce the same rows, counters, foreign-key effects and errors.
Conflict policies, trigger programs and referential actions retain
their behavior. The classifier can evaluate these operations
without loading the standalone proofs.

Related declarations share namespace blocks. Each file has at most
350 code lines in scc 3.7.0. No old path survives only to forward
imports.

## Evidence

D6.2 fingerprints against Query check declaration names, types,
bodies, visibility and axiom dependencies. Lake shake, the import
checks and the classifier audit check dependency boundaries.
Kernel examples and conformance tests exercise table changes,
updates, foreign keys and triggers. Full tests and the verdict
check integration.

## Constraints

The write rules and the foreign-key actions depend on shared
operations. Grouping by SQL command alone can create cycles.
Table changes must preserve the relation between the catalog
and the stored rows. Statement dispatch belongs to Execution.
