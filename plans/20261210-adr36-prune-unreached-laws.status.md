# Status: ADR 0036 Pre-Phase-3a — Prune Strictly Unreferenced Model Laws

Date: 2026-12-10.
State: IN PROGRESS.
Task file: [20261210-adr36-prune-unreached-laws.task.md](20261210-adr36-prune-unreached-laws.task.md).
Governing ADR: [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md) (D6.3).
Base branch: `adr-0036-slice-2` (`e7014711`, stacked on PR #551 `d25e8064` / PR #540 `15600bb4`).
Pre-deletion Nix `declarationFingerprints` digest: `fd8572326811899ebe9ebe894828af8742d3d72a0aeac244f3497ec4e5110f83` (`14,881` declarations).
Pre-deletion Nix `unreachedModelLaws`: `3,244` total model theorems, `1,958` reached, `1,286` unreached (`401` named only in tests/docs, `15,878` unreached code lines).

## Relevant files

- Target modules: `packages/belay-sqlite-model/Belay/Sqlite/Model/**/*.lean` (local pre-deletion estimate: `48` whole files + `152` partial files; `552` strictly unreferenced theorems, `6,671` theorem code lines)
- Specification & manifests: `docs/adr/adr-0036-concept-modules-and-encapsulation.md` (Owner Decision 15), `packages/belay-sqlite-model/lakefile.toml`, `packages/belay-sqlite-model/Belay/Sqlite/Model.lean`, `tests/concept_dag_ratchet.json`
- Documentation: `docs/development/lean-simplification-goal.md`

## Progress log

- 2026-12-10: Created pre-Phase-3a unreached-law pruning task and status files stacked on `adr-0036-slice-2` (`e7014711`) (`1075d066`); resolved all 4 Claude Code review findings (`20261210T091221Z-1075d066`: added Owner Decision 15 + Stage 2b to ADR 0036, added capability-group retention check, marked pre-deletion counts as local estimates, and added `just test-nix` + `just test-scheduled-checks`).
