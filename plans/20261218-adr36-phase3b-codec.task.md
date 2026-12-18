# ADR 0036 Phase 3b. Codec

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2, D4 through D6 and Phase 3b apply.

## Observable behavior

Model.Codec exports the same JSON instances, term encoders and
messages. The same cases decode and round-trip. Generated terms
still represent the original data. The core model and its executable
root remain independent of JSON and the Lean compiler API.

Related transport declarations share a namespace. Each file has at
most 350 code lines in scc 3.7.0. No module exists solely to forward
an old import.

## Evidence

D6.2 fingerprints against Execution check names, types, bodies,
visibility and axiom dependencies. Lake shake and the package and
import checks cover the dependency boundaries. The conformance
fixtures, kernel examples, SQL file checker and full verification
cover the instances and native library loading.

## Constraints

The public entry point also exports Lean.Data.Json. Keep the
separate Codec library and its native name. The surface must load
the value encoders before the first precompiled client.
