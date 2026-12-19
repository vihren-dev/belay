# ADR 0036 integration

Created 2026-12-19. DONE.

See the [integration task](20261219-adr36-integration.task.md),
[CI tiers](../docs/development/ci.md) and [Phase 4 evidence](20261218-adr36-phase4-surface.status.md).

Resolved the four conflicts with `71b1e18e` on #558. CONTRIBUTING and
ADR 0020 use main's verification tiers. The only change to main's
justfile is the ModelExamples build. AGENTS retains the Lean, delegation
and review rules and makes the workspace exceptions explicit.

Focused checks cover recipe limits, review and review ranges, test
ownership, CI scope, CI checks, CI workflow and docs. Each carry-forward
merge checks the changed paths against the original PR tip, including
the complete Lean tree, and retains both parents.

| PR | Original tip |
| --- | --- |
| #558 | `f33706c6` |
| #559 | `73cebaf1` |
| #560 | `1b70bf15` |
| #561 | `d93adc33` |
| #562 | `a4fbaecf` |
| #563 | `da04c093` |
| #565 | `16991ba2` |
| #566 | `f063f9b5` |
| #567 | `0cb65a3e` |
| #568 | `85d52894` |
| #569 | `b8ea695b` |
| #570 | `b1006877` |
| #571 | `b8a4b4d2` |
| #572 | `ef4f53bd` |
| #573 | `0a26bb0b` |
| #575 | `3291cbce` |
| #576 | `f6d0cbff` |

The Nix Phase 4 declaration comparison at `6099670a` passed. The
19,166 inventory rows matched both the Phase 4 baseline and the
original Phase 4 result byte for byte before the tools retired.

Updated the [ADR](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [milestones](../docs/development/lean-simplification-goal.md) for
the measured rebuild behavior and line counts. The 139 unreached
Phase 3a theorems remain for a separate usage audit. The original PR
reviews still cover the implementation. The merge retains the reviewed
CI configuration and changes no Lean sources or correctness guarantees.

Final Nix reports passed all 372 PR tests, 1,598 full-suite tests,
56 scheduled checks and 103 host Nix checks. The verdict across
62 groups recorded 5,824 agreements, 2,102 unsupported cases and
zero disagreements. The changed paths for all 17 merges exclude
Lean sources, package inputs and the original declaration manifests.
