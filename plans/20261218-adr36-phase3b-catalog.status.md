# ADR 0036 Phase 3b. Catalog status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3b-catalog.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Forms](20261218-adr36-phase3b-forms.status.md).

## Progress

Grouped the 86 Catalog modules apart from Exec into two executable modules
and 15 law modules. Lookup and selection after ADD COLUMN need
separate owners because the parent pair facts depend on lookup.

## Design and focused checks

DatabaseData does not need a direct import of Forms.Exec because
CatalogData exports it. The comparison includes the Catalog facade
on both sides to account for exports from the package root. The
focused checks cover the neutral structural consumer, classifier
dependencies, the module graph, Lake shake and documentation links.
StoredCellLaws is the largest file with 297 code lines measured by
scc 3.7.0.

## Preservation

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3b-catalog-preservation.json) records the
Forms tip at `f063f9b5`. Nix preserved all 15,236 model and example
declarations without exceptions. The Nix documentation inventory
checked all 7,762 authored entries. The dependency report loaded all
1,599 selected modules.

## PR review

The full review against Forms reported no findings.

## Verification

All 1,625 tests in the 26 Nix suites passed. The verdict over 62
frozen corpora recorded 5,824 agreements, 2,102 unsupported cases and
no disagreements. All 56 scheduled checks and 103 host Nix tests passed.
