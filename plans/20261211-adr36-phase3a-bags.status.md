# Status: ADR 0036 Phase 3a PR #1 — `Bags` Relocation, Closure Split, and `module` Conversion

Date: 2026-12-11.
State: IN PROGRESS.
Task file: [20261211-adr36-phase3a-bags.task.md](20261211-adr36-phase3a-bags.task.md).
Governing ADR: [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md) (D2, D3.3, D4, D5, D6.2, Phase 3a PR #1).
Base branch: `adr-0036-prune-unreached-laws` (`90041f96`, PR #553, stacked on PR #552 `e7014711` / PR #551 `d25e8064` / PR #540 `15600bb4`).
Starting Nix `declarationFingerprints` digest (`90041f96`): `0de7c4525252365bca22cc87a8d39f2675cc0888d7ad970a800f48647015a861` (`14,747` declarations).

## Relevant files

- Target concept: `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags.lean`, `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/**/*.lean`
- Importers: `packages/belay-sqlite-model/Belay/Sqlite/Model/**/*.lean`, `packages/verifier-conformance/VerifierConformance/Tooling/Conformance/PossibleOutputs.lean`, `tests/model/Bags/BagExamples.lean`, `tests/model/Queries/Steps/OrderStepExamples.lean`
- Manifests & checks: `packages/belay-sqlite-model/lakefile.toml`, `tests/test_model_examples.py`, `plans/adr36-phase3a-bags-preservation.json`

## Progress log

- 2026-12-11: Created Phase 3a PR #1 (`Bags`) task and status files stacked on `adr-0036-prune-unreached-laws` (`90041f96`) (`3f50ebe6`); resolved all 4 Claude Code review `should` findings (`20261211T122717Z-3f50ebe6`: aligned `ND.ext`/`ND.instLawfulMonad` target to `Bags/BagLaws.lean` per ADR 0036 D4.2, removed `nix develop` wording, added `just test-nix` and `just test-scheduled-checks`, and pinned D4.2 reachability check to cached Nix `theoremDependencies`).
