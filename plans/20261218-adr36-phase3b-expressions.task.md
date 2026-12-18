# ADR 0036 Phase 3b. Expressions

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

Evaluating an expression on a row produces the same result or fault.
Truth tests, comparisons, arithmetic, scalar calls, IN probes and
subquery callbacks keep their SQL behavior. Executable imports do
not load the standalone laws. The same proofs remain available
through the public model root.

Related declarations share namespace blocks. No forwarding modules
remain. Each Lean file has at most 350 code lines in scc 3.7.0.

## Evidence

D6.2 fingerprints against Catalog check names, visibility, types,
bodies and axioms. The classifier audit, Lake shake, package import
and documentation checks cover module boundaries. Kernel examples
and conformance tests exercise comparisons, NULLs, expression faults,
and query evaluation. The full tests and verdict cover integration.

## Constraints

Expression evaluation accepts a subquery callback. Query evaluation
depends on this layer. A dependency on Query would introduce a cycle.
Call safety and derived column proofs use facts from lower concepts.
