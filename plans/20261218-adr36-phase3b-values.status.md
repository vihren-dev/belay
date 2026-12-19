# ADR 0036 Phase 3b. Values status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3b-values.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Certificates](20261218-adr36-phase3b-certificates.status.md).

## Progress

Mapped all 87 source modules under Values apart from Exec to 25
owners. The grouped imports form a DAG. Three law modules retain
the declarations of the 15 existing law files.

## Design and review notes

The Values facade exports nine JSON declarations that a comparison
of leaf modules alone can misclassify as private. The comparison
therefore includes the facade on both sides.

The largest file is Scalar.Text with 301 code lines measured by scc 3.7.0.
Lake shake identified a redundant Json.Bytes import in Jsonb, now removed.
After review, Scalar.FunctionLaws uses one Model namespace with nested
blocks. The JSON files no longer reopen namespaces already in scope.

Focused checks cover model examples, the concept DAG, Lake configuration,
package imports, the classifier dependency boundary and documentation links.

## Preservation

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3b-values-preservation.json) records the
Certificates tip at `da04c093`. Nix preserved all 15,236 model and
example declarations without exceptions. The documentation inventory
checked all 7,762 authored entries. The dependency report loaded all
1,694 selected modules.

## Conformance inputs

The first evaluation of the full Nix test target found the old
Scalar.LiteralData path in the conformance input list. The file set
now names Scalar.Values, which owns those declarations.

The bundled stateful coverage check copied unrelated scalar functions
from the merged file. Its source selection now follows the LiteralData
namespace boundaries and copies only the original range check.

## Verification

All 1,625 tests in the 26 Nix suites passed, including the stateful
coverage check. The verdict over 62 frozen corpora recorded 5,824
agreements, 2,102 unsupported cases and no disagreements. All 56
scheduled checks and 103 host Nix tests passed.
