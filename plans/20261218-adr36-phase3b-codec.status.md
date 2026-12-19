# ADR 0036 Phase 3b. Codec status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3b-codec.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Execution](20261218-adr36-phase3b-execution.status.md).

## Progress

The seven transport modules fit in one file. Their dependency order
keeps the value encoders before the compound encoders that use them.

## Checks

The verification scope includes the Codec
build, Lake shake, the combined model and conformance import graph,
the classifier, package boundaries, model examples and source links.

## Phase 3b measurement

The [milestone record](../docs/development/lean-simplification-goal.md)
counts 13,297 fewer maintained Lean code lines across Phase 3b.
The standalone Nix counter used the tracked Lean files at the end of
Phase 3a and the consolidated tree, including tools and tests.
The Nix build used scc 3.7.0 and counted 247 code lines in Transport.
The largest file in the model directory has 341 code lines. The
counter output is `/nix/store/pcm2wwwh6qs3h9ga0lql2rqdwm0f0y69-belay-phase3b-counts`.

## Preservation

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3b-codec-preservation.json) records
the Execution tip at `ef4f53bd`. Nix preserved all 15,236 model and
example declarations without exceptions. The Nix documentation
inventory checked all 7,762 authored entries. The dependency
report loaded all 847 selected modules.

## Review

The review against Execution found one stale section description.
The guide now describes the JSON encoders for preparation errors,
restrictions and script issues and the term encoders that follow.

## Verification

All 1,625 tests in the 26 Nix suites passed. The verdict over 62
frozen corpora recorded 5,824 agreements, 2,102 unsupported cases and
no disagreements. All 56 scheduled checks and 103 host Nix tests passed.
