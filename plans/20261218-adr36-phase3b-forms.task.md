# ADR 0036 Phase 3b. Forms

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

The syntax types, syntax equality, statement and expression tests,
column reads, clock reads and pragma widths keep their behavior.
The classifier can use the checks without loading standalone laws.
The original Lean declaration names, types and visibility remain
available from the package roots.

Related declarations share namespaces. Files contain at most 350
code lines as counted by scc 3.7.0. No forwarding modules remain.

## Evidence

D6.2 fingerprints against Values check types, bodies, visibility,
names and axioms. The classifier check, Lake shake, package tests,
module graph and documentation checks cover the source boundaries.
The kernel examples, conformance suites and frozen-corpus verdict
exercise syntax and resolved forms in complete statements.

## Constraints

The executable syntax comparison needs its correctness theorem.
The syntax and resolved namespaces use some of the same names.
Import order and scope affect how Lean resolves them.
