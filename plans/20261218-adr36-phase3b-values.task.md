# ADR 0036 Phase 3b. Values

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

Model clients see the same SQL values, conversions, comparisons,
arithmetic and built-in functions. JSON and date/time calls keep the
same accepted inputs, results and failure modes. The classifier can
execute these operations without the separate law modules.

Each file groups related declarations within the 350 code line
limit measured by scc 3.7.0. Related declarations share namespace
blocks. The public model roots and declaration names remain stable.

## Evidence

D6.2 fingerprints against Certificates preserve statements, types,
bodies, visibility and axioms. The compiled classifier check,
package imports, Lake shake, concept graph and documentation checks
cover the source boundaries. Kernel examples and conformance tests
exercise the value semantics. Full tests and the frozen-corpus
verdict cover integration.

## Constraints

Json and DateTime both depend on Core and Scalar
for value operations. Merges must preserve the module import DAG.
Numeric and date formatting share helpers. Source references in
coverage tools and documentation must identify the new owners.
