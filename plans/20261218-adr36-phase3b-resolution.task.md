# ADR 0036 Phase 3b. Resolution

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

The same SQL forms resolve to the same statements, source bindings
and name traces. Unsupported forms, ambiguous names, incorrect
function arities and other preparation failures retain their errors.
Schema and transaction changes affect later resolution as before.
Executable imports keep standalone laws outside the classifier.

Declarations and visibility remain stable. Related declarations
share namespace blocks. No forwarding modules remain and each file
has at most 350 code lines in scc 3.7.0.

## Evidence

D6.2 fingerprints against Expressions cover names, types, bodies,
visibility and axiom dependencies. The classifier audit, Lake shake,
package checks and documentation tests cover the module boundaries.
The restriction registry and function catalog tests check the source
tables. Kernel examples and conformance tests cover name resolution,
DDL, SELECT and writes. The full tests and verdict verify integration.

## Constraints

Scope, SELECT, DDL and write resolution share types and operations
in both directions. Combining the wrong files can induce import
cycles. The simp attributes have to be registered before their use.
The registry test distinguishes restriction constructors from the
registry categories that classify them.
