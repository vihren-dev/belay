# Status: ADR 0036 Phase 3a PR #2 — `Certificates + Values` Relocation, Closure Split, and `module` Conversion

Date: 2026-12-11.
State: IN PROGRESS.
Task file: [20261211-adr36-phase3a-certificates-values.task.md](20261211-adr36-phase3a-certificates-values.task.md).
Governing ADR: [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md) (D2, D3.3, D4, D5, D6.1, D6.2, Phase 3a PR #2).
Base branch: `adr-0036-phase3a-bags` (`0856ef30`, PR #554, stacked on PR #553 `90041f96`).
Starting Nix `declarationFingerprints` digest (`0856ef30`): `78de75977023702ca501903393b803c03c4da025a8c8cb2174024af654d936bc` (`14,749` declarations).

## Relevant files

- Target concepts: `packages/belay-sqlite-model/Belay/Sqlite/Model/Certificates.lean`, `Certificates/**/*.lean`, `Values.lean`, `Values/**/*.lean`, `Shared/Values/**/*.lean`, `Frontend/Grammar/Operators.lean`, `Shared/Execution/{Comparison,Counters,RowOrder}.lean`, `Shared/Resolved/{ClockText,DateFunction,JsonFunction,Operators,Profile,ReservedNames,ScalarFunction}.lean`
- Downstream & anchors: `packages/belay-sqlite-model/lakefile.toml`, `packages/belay-sqlite-text/Belay/Sqlite/Frontend/Grammar/CompoundSelect.lean`, `packages/belay/Belay/Sqlite/Frontend/Grammar/SqlNameCorrections.lean`, `conformance/{resolve,query,row_write}_mutants.py`, `conformance/coverage_catalog.py`, `tests/test_model_examples.py`, `tests/concept_dag_ratchet.json`, `plans/adr36-phase3a-certificates-values-preservation.json`

## Progress log

- 2026-12-11: Created Phase 3a PR #2 (`Certificates + Values`) task and status files stacked on `adr-0036-phase3a-bags` (`0856ef30`, PR #554) (`11fb4035`); resolved the single Claude Code review `should` finding (`20261211T180527Z-11fb4035`: corrected `Values/Json/Resolution.lean` Codec reason to `Lean.ToExpr` for `Resolved.JsonFunction`).
