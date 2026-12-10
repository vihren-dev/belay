# ADR 0036 Pre-Phase-3a: Prune Strictly Unreferenced Model Laws (D6.3)

Date: 2026-12-10.
Status: IN PROGRESS.
Governing specification: [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md) (D6.3 unreached-law audit; owner decision of 2026-12-10 to delete truly unused model theorems before Phase 3a).

## What must be true when this task is done

1. **All strictly unreferenced model theorems deleted cleanly (`552` theorems across `200` modules, `6,671` theorem code lines before whole-file header savings).**
   - Every authored theorem in `packages/belay-sqlite-model/` that is:
     - reported as unreached by `unreachedModelLaws` (not reached from compiled `belay`, `belay-sqlite-text`, `verifier-conformance`, `modelExamplesPackage`, non-theorem model definitions/`Type`-valued instances, or global/scoped model attributes/instances), AND
     - NOT mentioned by name (nor transitively required by any theorem mentioned by name) in `packages/belay`, `packages/belay-sqlite-text`, `packages/verifier-conformance`, `tests/`, `conformance/`, `examples/`, `docs/`, `skills/`, or `README.md`
     is removed cleanly from `packages/belay-sqlite-model/`.
   - The `48` model modules whose authored declarations are 100% in this deletion set are deleted as whole files, with their imports removed from `Belay/Sqlite/Model.lean` (or any other importing model module) and any dead references in Verso docstrings (`{name}`) updated so `publicDocumentation` and `--wfail` builds remain clean.
   - `packages/belay-sqlite-model/lakefile.toml` `globs` is re-synced via `python3 -m tools.sync_model_lakefile` (`1,240 - 48 = 1,192` sorted entries, or fewer if any additional law-only module becomes empty).
   - Obsolete edges in `tests/concept_dag_ratchet.json` referencing deleted modules are pruned.

2. **Zero capability loss and full build/documentation/test integrity.**
   - Every Lean package (`modelPackage`, `textPackage`, `surfacePackage`, `verifierConformance`, `modelExamplesPackage`) builds cleanly with `--wfail`.
   - `publicDocumentation` passes with `complete = true` and `0` documentation gaps.
   - All `just test-source`, `just test-full` (all `26` `testReports` Nix suites including all `9` `surface*` tactic suites and `modelExamples`), and `just verdict` (`0` `DISAGREE` across all 61 corpora + `synthetic-workload`) pass cleanly.

3. **New Phase 3a baseline digest and simplification-goal credit recorded.**
   - This is a non-preservation deletion PR (no `declarationPreservation` manifest); the post-deletion Nix `declarationFingerprints` declaration count and raw SHA-256 `digest.sha256` are recorded in the status file as the starting baseline for Phase 3a PR #1 (`Bags`).
   - Post-deletion `unreachedModelLaws` counts and exact `scc 3.7.0` net code lines deleted across `packages/ + tests/` are recorded in `docs/development/lean-simplification-goal.md` (genuine line reduction credit, unlike Slice 2's zero-credit transfer).

## Verification and test suite

- **Unit and source checks (`just test-source`):**
  - `tests/test_model_package.py`, `tests/test_concept_dag.py`, `tests/test_lean_categories.py`, `tests/docs_test.py`, `tests/test_unreached_model_laws.py`, and all remaining source checks.
- **Nix builds and end-of-task checks:**
  - `nix-build build-support/default.nix -A publicDocumentation -A declarationFingerprints -A unreachedModelLaws -A modelExamplesPackage`
  - `just test-full` (all `26` `testReports` Nix suites) and `just verdict`.
  - Every commit reviewed by Claude Code (`REVIEWER=claude python3 -m tools.review @-`).

## Key tricky implementation points

- **Preserve all protected theorems and their transitive helpers:** Never delete any theorem named in `tests/surface`, `tests/*.py`, `packages/belay` `Lean.Name` tactic literals, `docs/`, `README.md`, or `skills/`, nor any model theorem transitively referenced by them.
- **Keep `packages/belay-sqlite-model/Belay/Sqlite/Model.lean` and `lakefile.toml` in sync:** Whenever a whole `.lean` file is deleted, remove its `import` from `Belay/Sqlite/Model.lean` (or any intermediate umbrella/law file that imported it) and run `python3 -m tools.sync_model_lakefile` so `tests/test_model_package.py` passes.
- **Verso `{name}` docstring links:** If a kept declaration's Verso docstring cites a deleted theorem with `{name}`, Lean's `--wfail` / `publicDocumentation` will fail elaboration; remove or reword the stale reference cleanly.
- **Unused imports and `variable`s after partial deletions:** Deleting theorems from a partial file may leave unused `variable`s or imports; keep the file compiling cleanly under `--wfail` (`lake build --wfail`).
