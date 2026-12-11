# Task: ADR 0036 Phase 3a PR #1 — `Bags` Relocation, Closure Split, and `module` Conversion

Date: 2026-12-11.
Status: IN PROGRESS.
Status file: [20261211-adr36-phase3a-bags.status.md](20261211-adr36-phase3a-bags.status.md).
Governing ADR: [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md) (D2, D3.3, D4, D5, D6.2, Phase 3a PR #1).

## Goal

Convert the leaf concept `Belay.Sqlite.Model.Bags` into a `module`-encapsulated concept with a law-free executable facade (`Belay.Sqlite.Model.Bags.Exec`), hidden evaluator bodies by default (`import all` in same-concept law files), minimal documented `@[expose]` annotations, and 1:1 declaration preservation relative to `adr-0036-prune-unreached-laws` (`90041f96`).

This is a Phase 3a PR: perform mechanical splits and `module` conversion only — **zero file/namespace merging** (reserved for Phase 3b) and **zero law deletions** (verified by D6.2 `declarationPreservation`).

## Observable behavior when done

1. **Public and executable facades (`Belay.Sqlite.Model.Bags` and `Belay.Sqlite.Model.Bags.Exec`, ADR 0036 D4.1):**
   - `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/Exec.lean` is a `module` file that `public import`s all executable `Bags` modules and imports zero `*Laws` or `Internal/*` modules.
   - `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags.lean` is a `module` file that `public import`s `Belay.Sqlite.Model.Bags.Exec` and all public non-executable / `*Laws` `Bags` modules, and imports zero `Internal/*` modules.
2. **Law-free `Bags.Exec` closure (ADR 0036 D4.2):**
   - No `*Laws` module (and no theorem-only module such as `Bags.Algebra`) enters `Belay.Sqlite.Model.Bags.Exec`'s import closure.
   - Every source-written kernel `theorem` (both public and `private`) and `Prop`-valued typeclass `instance` declared in `Belay.Sqlite.Model.Bags.Exec`'s import closure is transitively referenced in the compiled constant graph by a non-theorem definition or `Type`-valued instance of `Belay.Sqlite.Model.Bags.Exec`.
   - In particular, the four unreferenced declarations identified in ADR 0036 D4.2 (`Bag.card_ofList`, `Bag.ofList_append`, `ND.ext`, `ND.instLawfulMonad`) and all other standalone theorems currently inside the 20 `Classify`-closure `Bags` modules live in `*Laws.lean` modules outside `Bags.Exec`.
3. **Lean `module` conversion with hidden bodies by default and `import all` (ADR 0036 D5.1, D5.2):**
   - Every `.lean` file in `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/` and `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags.lean` starts with `module`.
   - Executable evaluator/choice modules use plain `public section` (hidden bodies by default; no blanket `@[expose]`).
   - `@[expose]` is used strictly for:
     - type-level definitions (`inductive`, `structure`, `Quotient`/`Monad` definitions unfolded in signatures), and
     - an explicitly documented minimal set of definitions where cross-concept kernel or definitional reduction (`decide`, `decide +kernel`, `rfl`, or Verso `{assert}`) is required, each carrying a one-line comment explaining why a characterizing lemma cannot substitute.
   - Characterizing API lemmas are preferred over `@[expose]` (for example, providing/exporting a characterizing lemma for `Ranked.windowLists` rather than exposing its body, per ADR 0036 D5.2 / pilot P7).
   - Same-concept `*Laws.lean` and `Bags/Internal/*.lean` modules use plain `public section` (no `@[expose]`) and private `import all` of `Bags` executable modules (never `public import all`), keeping proof terms in `.olean.private`.
   - Any `Bags/Internal/*.lean` module is imported privately only inside `Bags/` (never `public import`, never imported by `Bags.lean`, `Bags/Exec.lean`, or outside `Bags/`).
   - `lake shake` has been run on all `Bags` modules so their imports are minimal.
4. **Downstream imports, examples contract, and manifest sync (ADR 0036 D3.3, D4.1, D4.3):**
   - All non-theorem `Classify`-closure importers of `Bags.*` outside `Bags/` (`Queries.Evaluation.BlockCertificate`, `NestedCheck`, `NestedCompound`, `PossibleResults`, `QueryEval`, `Queries.Steps.RankedRun`, `Schema.Dispatch.ExpressionBodyListings`, `VerifierConformance.Tooling.Conformance.PossibleOutputs`) import `Belay.Sqlite.Model.Bags.Exec` instead of leaf `Bags` modules.
   - Other non-`Bags` model files importing `Bags.*` (including still-unsplit higher-concept mixed files `Certificates.Certainty`, `Shared.Execution.Output`, `Shared.Execution.RowOrder`, and higher-concept law files) import `Belay.Sqlite.Model.Bags.Exec` and/or the specific `Belay.Sqlite.Model.Bags.*` law/non-exec modules they use (never `Bags.Internal.*`).
   - `tests/model/Bags/BagExamples.lean` and `tests/model/Queries/Steps/OrderStepExamples.lean` import `Belay.Sqlite.Model` instead of `Belay.Sqlite.Model.Bags.*`.
   - `tests/test_model_examples.py` allows the public package roots (`Belay.Sqlite.Model`, `Belay.Sqlite.Model.Finders`, `Belay.Sqlite.Model.Codec`, `VerifierConformance`) and rejects leaf `Belay.Sqlite.Model.Bags.*` imports from `tests/model/`.
   - `packages/belay-sqlite-model/lakefile.toml` `globs` is synced via `tools/sync_model_lakefile.py`.
   - All `.lean` files stay within `≤ 350` `scc 3.7.0` code lines and all `.py`/`.nix` files stay strictly `< 200` physical lines (R12).
5. **1:1 declaration preservation (ADR 0036 D6.2):**
   - `plans/adr36-phase3a-bags-preservation.json` records `baseRevision: "90041f96"` and raw parent Nix `declarationFingerprints` digest `0de7c4525252365bca22cc87a8d39f2675cc0888d7ad970a800f48647015a861`.
   - Zero declarations are deleted or renamed; `movedToExamples` is empty; `newlyHidden` lists only intentionally hidden internal declarations (if any); `newlyAdded` lists only intentionally added characterizing API lemmas (if any).
   - Nix `declarationPreservation` passes against `plans/adr36-phase3a-bags-preservation.json`.

## Verification and test suite

- **D4.2 executable-closure reachability check on `Belay.Sqlite.Model.Bags.Exec`:** Verify against the cached Nix `theoremDependencies` derivation (combined with `lean --deps-json` import closure and source-declaration / `privateToUserName?` classification — never recompiling the model) that `Belay.Sqlite.Model.Bags.Exec`'s import closure contains zero `*Laws` modules and that 100% of source-written theorems (public and `private`) and `Prop`-valued instances in `Belay.Sqlite.Model.Bags.Exec`'s closure are transitively referenced in the compiled constant graph by non-theorem definitions or `Type`-valued instances of `Belay.Sqlite.Model.Bags.Exec`.
- **`tests/test_model_examples.py`:** Unit tests confirm `Belay.Sqlite.Model` root imports are accepted while leaf `Belay.Sqlite.Model.Bags.*` imports are rejected.
- **Nix preservation & documentation checks:**
  - `nix-build --no-out-link -E 'let p = import ./build-support {}; in p.declarationPreservation { manifest = ./plans/adr36-phase3a-bags-preservation.json; }'` passes.
  - `nix-build --no-out-link ./build-support -A publicDocumentation` reports `complete = true` with zero gaps.
  - Record the new Nix `declarationFingerprints` raw `digest.sha256` in the status file as the parent digest for Phase 3a PR #2 (`Certificates + Values`).
- **Full repository regression suite:**
  - `just test-full`: all source checks, `publicDocumentation`, and all `26` Nix `testReports` suites pass (including `model_bag_imports_test.py`, `model_bag_axioms_test.py`, `model_run_imports_test.py`, `test_concept_dag.py`, `test_model_package.py`, `test_model_examples.py`, `modelExamples`).
  - `nix-build integrity/judge.nix -A verdict`: `0` `DISAGREE` across all 62 corpora.
  - `just test-nix`: all host Nix checks pass.
  - `just test-scheduled-checks`: all scheduled corpus-writer checks pass.

## Key tricky points

- **`tests/model_bag_imports_test.py` with `module` files:** `tests/model_bag_imports_test.py` runs `lean --deps` on every file under `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/`. Verify that `lean --deps` works on `module` files (including `import all` and `public import`) and that `Bags/Exec.lean` only imports `Bags.*` and `Init`.
- **`tests/model_bag_axioms_test.py`:** Prints axioms of `AUDITED_THEOREMS` via `import Belay.Sqlite.Model` + `import Belay.Sqlite.Model.Finders`. Every audited `Bags` theorem must remain publicly exported by `Belay.Sqlite.Model.Bags` (and therefore `Belay.Sqlite.Model`) under its exact existing name and namespace.
- **`ND.instLawfulMonad` and `ND.ext`:** Moving `ND.instLawfulMonad` and `ND.ext` together from `Bags/ND.lean` to `Bags/BagLaws.lean` (per ADR 0036 D4.2) means non-`Bags` proof files that rely on `LawfulMonad ND` or `ND.ext` (e.g. `Queries.Steps.BlockCertainty`, `Queries.Steps.BlockListing`, `Certificates.Certainty`) must import `Bags.BagLaws` (or a `Bags` law module that imports it).
- **Bare `:= rfl` proofs on hidden bodies:** As pilot P4 showed, inside same-concept `import all` law files, `:= rfl` as a term proof may fail on hidden definitions unless written `:= by rfl` (or `simp`).
- **`PublicDocInventory`:** Only declarations reachable via `public import` from `Belay.Sqlite.Model` / `Belay.Sqlite.Model.Finders` require Verso docstrings. Every public declaration in `Bags` (including any newly added characterizing lemma) must have a checked Verso docstring (`set_option doc.verso true`).
- **`build-support/default.nix` line limit:** Currently `192` physical lines (`< 200` limit); PR #1 should not need to touch `build-support/default.nix`.
- **`tests/test_model_examples.py` root vs. prefix check:** `ALLOWED_PRODUCTION_PREFIXES` currently checks `Belay.Sqlite.Model.` (with trailing dot), which does not match the bare root `Belay.Sqlite.Model` until root names are explicitly allowed.
