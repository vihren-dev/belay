# ADR 0036 Phase 3b. Catalog

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

Clients can look up the same tables, columns, indexes, parent keys
and triggers. Row storage, strict typing and key checks keep their
behavior. Catalog updates have the same effects on object positions
and database contents. The same proofs remain available without
loading proof modules during classification.

Related definitions share namespace blocks. No forwarding modules
remain. Each Lean file has at most 350 code lines in scc 3.7.0.

## Evidence

D6.2 fingerprints against Forms check declaration names, visibility,
types, bodies and axioms. The neutral model consumer, compiled
classifier check, Lake shake and package checks cover imports.
Schema examples and conformance tests exercise table updates,
foreign keys and trigger lookup. The full tests and verdict verify
integration and the frozen corpora.

## Constraints

The model ownership test compiles a structural consumer against
selected source modules. Parent key lookup and table changes share
several proof dependencies. The higher proof imports must follow
the new owners without introducing a cycle.
