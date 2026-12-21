# ADR 0036 Phase 3b. Expressions status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3b-expressions.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Catalog](20261218-adr36-phase3b-catalog.status.md).

## Progress

The 41 modules in Expressions apart from Exec now form two executable
modules and seven law modules. Operations owns nonrecursive SQL
operations and the evaluation context. ExprEval traverses expressions
and arguments. A callback supplies subquery results, keeping Query
out of the expression evaluator's imports.

## Design and focused checks

The comparison includes the Expressions facade on both sides to
account for exports from the package root. Focused checks cover the
Lake build, Lake shake, declaration comparison, package imports,
model examples, the module graph and documentation links.
InProbeLaws is the largest file with 244 code lines under scc 3.7.0.

## Preservation

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3b-expressions-preservation.json) records
the Catalog tip at `0cb65a3e`. Nix preserved all 15,236 model and
example declarations without exceptions. The Nix documentation
inventory checked all 7,762 authored entries. The dependency
report loaded all 1,567 selected modules.

## PR review

The review identified stale link labels and comments in the proof
target record, the simplification laws and their fixture. They now
name the merged files. The module count above covers both executable
and proof modules in the directory.

## Verification

All 1,625 tests in the 26 Nix suites passed. The verdict over 62
frozen corpora recorded 5,824 agreements, 2,102 unsupported cases and
no disagreements. All 56 scheduled checks and 103 host Nix tests passed.
