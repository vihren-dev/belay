# ADR 0036 Phase 3b. Query

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

For each resolved query and database, evaluation admits the same
outputs and errors. Row multiplicity, ties, NULLs, grouping and
correlated subqueries retain their semantics. Certificate search
stays available through Finders. The executable classifier checks
certificates without importing search or standalone proofs.

The Query files group related declarations in shared namespace
blocks. Each file has at most 350 code lines in scc 3.7.0. No old
path survives only to forward imports.

## Evidence

D6.2 fingerprints against Resolution check names, types, bodies,
visibility and axiom dependencies. The import checks, classifier
audit and Lake shake check the boundaries. Kernel examples and
conformance tests exercise query semantics and certificate checking.
The full tests and verdict verify integration.

## Constraints

Readiness proofs in Calm use results from Steps. Steps in turn
uses readiness conditions for nested evaluation. The laws of
compound queries also depend on Eval. These edges must remain
acyclic. The Finders root lies outside Query.Exec and Query.
