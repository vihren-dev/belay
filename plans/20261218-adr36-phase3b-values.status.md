# ADR 0036 Phase 3b. Values status

Created 2026-12-18. IN PROGRESS.

See the [task](20261218-adr36-phase3b-values.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Certificates](20261218-adr36-phase3b-certificates.status.md).

## Progress

Mapped all 87 source modules under Values apart from Exec to 25
owners. The grouped imports form a DAG. Three law modules retain
the declarations of the 15 existing law files.

## Focused verification

The focused Values build passed all 34 jobs. Lake shake found a
redundant Json.Bytes import in Jsonb. Removing it left the build
and import check clean. The largest file is Scalar.Text with 301
code lines measured by scc 3.7.0.

A comparison that selected only leaf modules classified nine old
JSON declarations as private. The complete Nix baseline exports
all nine. Including the Values facade on both sides reproduced
the package visibility. All 1,958 entries matched, including names,
types, bodies, visibility and axioms. The merged entries also
matched the Nix baseline directly.

## Preservation

The [manifest](adr36-phase3b-values-preservation.json) records the
Certificates tip at `da04c093`. Nix preserved all 15,236 model and
example declarations without exceptions. The documentation inventory
checked all 7,762 authored entries. The dependency report loaded all
1,694 selected modules.

The local rebuild also matched all 14,142 model declarations and
passed the classifier dependency check. The documentation links
passed after the Bags path corrections reached this branch.
