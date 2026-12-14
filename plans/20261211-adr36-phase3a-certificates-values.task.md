# Task: ADR 0036 Phase 3a PR #2 — `Certificates + Values` Relocation, Closure Split, and `module` Conversion

Date: 2026-12-11.
Status: IN PROGRESS.
Status file: [20261211-adr36-phase3a-certificates-values.status.md](20261211-adr36-phase3a-certificates-values.status.md).
Governing ADR: [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md) (D2, D3.3, D4, D5, D6.1, D6.2, Phase 3a PR #2).

## Goal

Relocate, closure-split, and convert the `Certificates` (stratum 2) and `Values` (stratum 3) concepts in `packages/belay-sqlite-model` to Lean `module` files with hidden evaluator bodies by default (`import all` in same-concept law files), minimal documented `@[expose]` annotations, law-free executable entry points, and 1:1 declaration preservation relative to `adr-0036-phase3a-bags` (`0856ef30`, PR #554).

This is a Phase 3a PR: perform mechanical relocation, mixed-file splitting, and `module` conversion only — **zero file/namespace merging** (reserved for Phase 3b) and **zero law deletions** (verified by D6.2 `declarationPreservation`).

## Observable behavior when done

1. **Concept relocation with zero upward edges (ADR 0036 D2.1):**
   - `Certificates/` holds all stratum-2 modules (`Certainty`, `CertaintyLaws`, `Search`, `FinderProposals`) plus `Certificates.lean`, importing only `Init`, `Bags`, and `Certificates`.
   - `Values/` holds all stratum-3 modules — existing `Values/DateTime/*`, `Values/Json/*` (excluding `Values/Json/Resolution.lean`, which belongs to `Belay.Sqlite.Model.Codec` / PR #8 and remains untouched), `Values/Scalar/*` (with `queryNumeric` split out of `Values/Scalar/Values.lean` because it depends on `ValueIssue` in `Shared.Resolved.Values`, stratum 7 `Resolution`), plus the relocated `Shared/Values/*`, `Frontend/Grammar/Operators.lean`, and the `10` `VALUES_SHARED_MODULES` (`Shared.Execution.{Comparison,Counters,RowOrder}`, `Shared.Resolved.{ClockText,DateFunction,JsonFunction,Operators,Profile,ReservedNames,ScalarFunction}`), organized cleanly under `Values/` (e.g., `Values/Core/` so `tests/test_concept_dag.py` stays acyclic while `Values/Json/Resolution.lean` remains in `Values/Json/` until PR #8).
   - `Values.DateTime.ClockReads` drops its unused `Shared.Catalog.ExprAny` import, and `Values.Json.JsonApply` imports `JsonFunction` from `Values` instead of `Shared.Resolved.QueryForm`, so every non-`Codec` `Values` module imports only `Init`, `Bags`, and `Values`.
   - `Frontend.Grammar.RewriteEdit` (stratum 4 `Forms`) remains outside `Values` for PR #3.
   - Deleted old paths (`Shared/Values/*`, `Frontend/Grammar/Operators.lean`, moved `Shared/Execution/*` and `Shared/Resolved/*` files) leave zero compatibility shims (ADR 0036 D6.1).
2. **Facades and law-free executable closures (ADR 0036 D4.1, D4.2):**
   - `Belay.Sqlite.Model.Certificates` (`Certificates.lean`) is a `module` file exporting the `Certificates` public API (excluding `FinderProposals`, which remains finder-isolated under `Belay.Sqlite.Model.Finders`). `Certificates.Certainty` is split so all standalone theorems (`eq_of_perm_of_allEqual`, `classesSingle_iff`, `cut_same`, `windowLists_same`, `window_of_certain`) live in `Certificates/CertaintyLaws.lean`, making `Certificates/Certainty.lean` (and `Certificates/Exec.lean` if provided; optional for small concepts per D4.1) 100% law-free.
   - `Belay.Sqlite.Model.Values.Exec` (`Values/Exec.lean`) is a `module` file that `public import`s all executable `Values` modules and imports zero `*Laws` or `Internal/*` modules.
   - `Belay.Sqlite.Model.Values` (`Values.lean`) is a `module` file that `public import`s `Belay.Sqlite.Model.Values.Exec` and all public `Values` `*Laws` modules (excluding `Values/Json/Resolution.lean` and any `Internal/*` modules).
   - Mixed `Classify`-closure `Values` files (`Shared.Execution.Counters`, `Shared.Execution.RowOrder`, `Shared.Values.Identifier`, `Values.Json.Group`, and any other `Values` module declaring standalone theorems) are split so every source-written kernel `theorem` (public or `private`) and `Prop`-valued typeclass `instance` in `Belay.Sqlite.Model.Values.Exec`'s and `Belay.Sqlite.Model.Certificates.Certainty`'s import closures is transitively referenced in the compiled constant graph by a non-theorem definition or `Type`-valued instance of those executable entry points.
3. **Lean `module` conversion with hidden bodies by default and `import all` (ADR 0036 D5.1, D5.2):**
   - Every `.lean` file in `Certificates/`, `Certificates.lean`, `Values/` (except `Values/Json/Resolution.lean`), and `Values.lean` starts with `module`.
   - Executable modules use plain `public section` (hidden bodies by default; no blanket `@[expose]`).
   - `@[expose]` is reserved strictly for type-level definitions (`inductive`, `structure`, `abbrev`/type aliases unfolded in signatures) and explicitly documented minimal definitions where cross-concept kernel or definitional reduction (`decide`, `decide +kernel`, `rfl`, Verso `{assert}`) is required, each carrying a one-line comment explaining why a characterizing lemma cannot substitute.
   - Characterizing API lemmas are preferred over `@[expose]`; any newly added public lemma has a checked Verso docstring with plain-words restatement and proof sketch (R2, R3).
   - Same-concept `*Laws.lean` and any `Internal/*.lean` modules use plain `public section` and private `import all` of their concept's executable modules (never `public import all`).
   - Every newly added module has a concise `/-! ... -/` module docstring (R9).
   - `lake shake` has been run on converted `Certificates` and `Values` modules so imports are minimal.
4. **Synchronized downstream imports, mutant/coverage anchors, examples, and manifests (ADR 0036 D3.3, D4.1, D4.3, D6.1):**
   - All downstream importers across `packages/belay-sqlite-model`, `packages/belay-sqlite-text`, `packages/belay`, and `packages/verifier-conformance` are updated to the new `Certificates` and `Values` entry points (executable `Classify`-closure importers use `Values.Exec` / `Certificates.Certainty`, never `*Laws`).
   - Path anchors in `conformance/resolve_mutants.py`, `conformance/query_mutants.py`, `conformance/row_write_mutants.py`, `conformance/coverage_catalog.py`, and any other affected conformance/test/doc files are updated in the same PR.
   - `tests/model/` examples importing `Certificates.*` or non-`Codec` `Values.*` (including moved `Shared/Values/*` and `VALUES_SHARED_MODULES`) switch to `import Belay.Sqlite.Model`; `tests/test_model_examples.py` rejects leaf `Belay.Sqlite.Model.Certificates.*` and non-`Codec` `Belay.Sqlite.Model.Values.*` imports from `tests/model/`.
   - `packages/belay-sqlite-model/lakefile.toml` `roots` (replacing moved roots) and sorted `globs` (via `tools/sync_model_lakefile.py`) and `tests/concept_dag_ratchet.json` (removing eliminated `Shared.Values` cyclic edges) are updated.
   - All `.lean` files stay within `≤ 350` `scc 3.7.0` code lines and all `.py`/`.nix` files stay strictly `< 200` physical lines (R12).
5. **1:1 declaration preservation (ADR 0036 D6.2):**
   - `plans/adr36-phase3a-certificates-values-preservation.json` records `baseRevision: "f3536ddc"` and the parent Nix `declarationFingerprints` digest `05feb829e0e623eba0b4a8d8493952aa3203d527c9930a186fac249c306116a0` under decision 16. The model sources match `0856ef30`.
   - Zero declarations are deleted or renamed; `movedToExamples` is empty; `newlyHidden` and `newlyAdded` list only intentionally hidden internal helpers or newly added characterizing API lemmas (if any).
   - Nix `declarationPreservation` passes against `plans/adr36-phase3a-certificates-values-preservation.json`.

## Verification and test suite

- **D4.2 executable-closure reachability check:** Verify against the cached Nix `theoremDependencies` derivation (combined with `lean --deps-json` import closure and source-declaration / `privateToUserName?` classification — never recompiling the model) that `Belay.Sqlite.Model.Certificates.Certainty` (or `Certificates.Exec`) and `Belay.Sqlite.Model.Values.Exec` contain zero `*Laws` modules in their closures and that 100% of source-written theorems (public and `private`) and `Prop`-valued instances in their closures are transitively referenced in the compiled constant graph by non-theorem definitions or `Type`-valued instances of those executable entry points.
- **`tests/test_model_examples.py` and `tests/test_concept_dag.py`:** Unit tests confirm leaf `Certificates.*` and non-`Codec` `Values.*` imports from `tests/model/` are rejected and no new directory cycles exist.
- **Nix preservation & documentation checks:**
  - `nix-build --no-out-link -E 'let p = import ./build-support {}; in p.declarationPreservation { manifest = ./plans/adr36-phase3a-certificates-values-preservation.json; }'` passes.
  - `nix-build --no-out-link ./build-support -A publicDocumentation` reports `complete = true` with zero gaps.
  - Record the new Nix `declarationFingerprints` raw `digest.sha256` in the status file as the parent digest for Phase 3a PR #3 (`Forms + Catalog + Expressions`).
- **Full repository regression suite:**
  - `just test-full`: all source checks, `publicDocumentation`, and all `26` Nix `testReports` suites pass.
  - `nix-build integrity/judge.nix -A verdict`: `0` `DISAGREE` across all 62 corpora.
  - `just test-nix`: all host Nix checks pass.
  - `just test-scheduled-checks`: all scheduled corpus-writer checks pass.

## Key tricky points

- **`Values/Json/Resolution.lean` stays in `Codec` until PR #8:** Do NOT convert `Values/Json/Resolution.lean` to `module` or import it from `Values.lean` / `Values/Exec.lean`, because it imports `Lean` to derive `Lean.ToExpr` for `Resolved.JsonFunction` (`Codec`, ADR 0036 D2). Update its `Shared.Resolved.JsonFunction` import to the new `Values` module path, keep `"Values"` in `TEAM_DIVISIONS` in `tests/test_concept_dag.py`, and place relocated base value modules under `Values/Core/` so `Values/Core` → `Values/{Scalar,DateTime,Json}` → `Values` forms an acyclic DAG.
- **`Values/Scalar/Values.lean` mixed-concept split:** `queryNumeric` references `ValueIssue` (`Shared.Resolved.Values`, stratum 7). Split `queryNumeric` out into a separate module under `Shared/Resolved/` (e.g. `Shared/Resolved/QueryNumeric.lean`, to be absorbed by `Resolution/` in PR #4) while keeping `NumericValue` through `realLiteral` in `Values/Scalar/Values.lean`.
- **`tests/model_finder_imports_test.py`:** `Certificates/FinderProposals.lean` is a finder module; keep it out of `Certificates.lean` and `Certificates/Certainty.lean` so finder isolation holds.
- **`tests/model_bag_axioms_test.py`:** Audits `Certificates.{search_found,search_exhausted,search_stopped,search_ne_stopped,eq_of_perm_of_allEqual,windowLists_same,classesSingle_iff}` and `Json.groupMembers_filter` via `import Belay.Sqlite.Model` + `import Belay.Sqlite.Model.Finders`; all must remain publicly exported under their exact names.
- **`packages/belay-sqlite-text` and `packages/belay`:** Both import moved `Values` modules (`Frontend.Grammar.Operators`, `Shared.Values.Declarations`); update them cleanly (`Belay.Sqlite.Model.Values.Exec` for `belay-sqlite-text` or `Belay.Sqlite.Model` for `belay`) and verify `textPackage` and `surfacePackage` build with zero warnings.
- **Mutant and coverage anchors:** Updating `conformance/{resolve,query,row_write}_mutants.py` and `conformance/coverage_catalog.py` must match the exact moved file paths so `tests/mutant_guards_test.py` and the Nix mutant suites pass.
