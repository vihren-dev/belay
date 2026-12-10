# ADR 0036 Pre-Phase-3a: Prune Strictly Unreferenced Model Laws (D6.3)

Date: 2026-12-10.
Status: IN PROGRESS.

Full end-of-task verification is pending on the revised tree after the review fixes.
The pending checks are `just test-full`, `just verdict`, `just test-nix` and `just test-scheduled-checks`.
Governing specification: [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md) (D6.3, Stage 2b, and Owner Decision 15 of 2026-12-10).

## What must be true when this task is done

1. **All strictly unreferenced model theorems deleted cleanly.** The filter that protects suffix and specific leaf-name references in documentation, tactics and tests reduced the superseded local estimate of 552 candidates (200 modules, 48 whole files) to 326 candidates (125 modules, 23 whole files).
   - Every authored theorem in `packages/belay-sqlite-model/` that is:
     - reported as unreached by `unreachedModelLaws` (not reached from compiled `belay`, `belay-sqlite-text`, `verifier-conformance`, `modelExamplesPackage`, non-theorem model definitions/`Type`-valued instances, or global/scoped model attributes/instances), AND
     - NOT mentioned by name (nor transitively required by any theorem mentioned by name) in `packages/belay`, `packages/belay-sqlite-text`, `packages/verifier-conformance`, `tests/`, `conformance/`, `examples/`, `docs/`, `skills/`, or `README.md`
     is removed cleanly from `packages/belay-sqlite-model/` unless retained for a capability-baseline reason below.
   - Any model module whose authored declarations are 100% in the deletion set is deleted as a whole file, with its imports removed from `Belay/Sqlite/Model.lean` (or any other importing model module) and any dead references in Verso docstrings (`{name}`) updated so `publicDocumentation` and `--wfail` builds remain clean.
   - `packages/belay-sqlite-model/lakefile.toml` `globs` is re-synced via `python3 -m tools.sync_model_lakefile`.
   - Obsolete edges in `tests/concept_dag_ratchet.json` referencing deleted modules are pruned.

2. **Capability-baseline retention check and full build/documentation/test integrity.**
   - Check the deletion set against the capability groups of `docs/development/lean-simplification-goal.md` (`S01–S17` and `M01–M13`, including public operator laws for `M13`): retain any law required for a capability group (or note any owner-approved loss) and record the retained, `unknown`, and lost capability groups in the milestone entry per the goal's scoring rules.
   - Every Lean package (`modelPackage`, `textPackage`, `surfacePackage`, `verifierConformance`, `modelExamplesPackage`) builds cleanly with `--wfail`.
   - `publicDocumentation` passes with `complete = true` and `0` documentation gaps.
   - `just test-source`, `just test-full` (all `26` `testReports` Nix suites including all `9` `surface*` tactic suites and `modelExamples`), `just verdict` (`0` `DISAGREE` across all 61 corpora + `synthetic-workload`), `just test-nix`, and `just test-scheduled-checks` pass cleanly.

3. **New Phase 3a baseline digest and simplification-goal credit recorded.**
   - This is a non-preservation deletion PR (no `declarationPreservation` manifest); the post-deletion Nix `declarationFingerprints` declaration count and raw SHA-256 `digest.sha256` are recorded in the status file as the starting baseline for Phase 3a PR #1 (`Bags`).
   - Post-deletion Nix `unreachedModelLaws` counts, exact `scc 3.7.0` net code lines deleted across `packages/ + tests/`, and the capability-group assessment (`retained` / `unknown` / `lost`) are recorded in `docs/development/lean-simplification-goal.md`.

## Verification and test suite

- **Unit and source checks (`just test-source`):**
  - `tests/test_model_package.py`, `tests/test_concept_dag.py`, `tests/test_lean_categories.py`, `tests/docs_test.py`, `tests/test_unreached_model_laws.py`, and all remaining source checks.
- **Nix builds and end-of-task checks:**
  - `nix-build build-support/default.nix -A publicDocumentation -A declarationFingerprints -A unreachedModelLaws -A modelExamplesPackage`
  - `just test-full` (all `26` `testReports` Nix suites), `just verdict`, `just test-nix`, and `just test-scheduled-checks` (per `AGENTS.md` end-of-task cadence).
  - Every commit reviewed by Claude Code (`REVIEWER=claude python3 -m tools.review @-`).

## Key tricky implementation points

- **Preserve all protected theorems and their transitive helpers:** Never delete any theorem named in `tests/surface`, `tests/*.py`, `packages/belay` `Lean.Name` tactic literals, `docs/`, `README.md`, or `skills/`, nor any model theorem transitively referenced by them.
- **Keep `packages/belay-sqlite-model/Belay/Sqlite/Model.lean` and `lakefile.toml` in sync:** Whenever a whole `.lean` file is deleted, remove its `import` from `Belay/Sqlite/Model.lean` (or any intermediate umbrella/law file that imported it) and run `python3 -m tools.sync_model_lakefile` so `tests/test_model_package.py` passes.
- **Verso `{name}` docstring links:** If a kept declaration's Verso docstring cites a deleted theorem with `{name}`, Lean's `--wfail` / `publicDocumentation` will fail elaboration; remove or reword the stale reference cleanly.
- **Unused imports and `variable`s after partial deletions:** Deleting theorems from a partial file may leave unused `variable`s or imports; keep the file compiling cleanly under `--wfail` (`lake build --wfail`).
