# Structural and declaration-graph audit for ADR 0036

Date: 2026-12-08. Audience: designers and reviewers of [ADR 0036](../../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
Status: complete local analysis on `af1802c9` (PR #533 base; `+4` model code lines relative to the
`d046996a` snapshot on which [E-MOD1](../bags-module-pilot/REPORT.md) ran) and compiled model
derivation `/nix/store/cbl487cbm7941rq9vqzsspn3dh6d57fh-belay-sqlite-model-0.1.0`. These figures are
source-structure measurements, not product-trust evidence in the sense of ADR 0011.

## Reproduction

1. Run the source, directory-cycle, and commit-history audit:

   ```bash
   python3 experiments/model-structure-audit/structural_audit.py \
     --rev af1802c9 \
     --out experiments/model-structure-audit/raw/structural-audit.json
   ```

2. Export the compiled kernel constant graph of `packages/belay-sqlite-model` with
   `tools/theorem_dependency_exporter.lean` against a built `belay-sqlite-model` library
   (`LEAN_PATH` pointing to `.lake/build/lib/lean`), then verify the 11-concept declaration
   partition, the `Classify` closure theorem split, and law-module fan-out:

   ```bash
   python3 experiments/model-structure-audit/verify_concept_dag.py \
     --deps /tmp/model_decl_deps.json \
     --out experiments/model-structure-audit/raw/concept-dag-audit.json
   ```

## Key findings (`raw/structural-audit.json`, `raw/concept-dag-audit.json`)

### 1. Package sizes, examples, and executable-vs.-law split (`af1802c9`)

- `packages/` holds `1,896` `.lean` files (`96,551` `scc 3.7.0` code lines on `af1802c9`, `96,547`
  on `d046996a`; `154,115` physical lines, of which `39,928` comment lines and `17,636` blank lines
  form `37.4%`, and `10,944` non-blank lines are structural header/wrapper lines, `11.3%`).
- `packages/belay-sqlite-model` (`1,483` files, `76,712` code lines) has median `46` code lines and
  `4` declarations per file (`35.3%` declare `≤ 2` items). Excluding example files, `210` distinct
  non-generic stems are split across `≥ 2` subdirectories (`438` files; `286` stems / `611` files
  when `*Examples` stems are included).
- Production example modules (`is_example_module` in `tests/test_model_package.py`) total `239`
  files (`8,376` code lines) in `belay-sqlite-model` (`238` `*Examples.lean` files including the `2`
  `Queries/Fixtures/*` files, plus `Values/Json/ExampleSupport.lean`, `19` code lines) and `10`
  files (`166` code lines) in `verifier-conformance` (`7` `*Examples.lean` files plus `3`
  `#guard`-only `QueryOutputs.lean` files), or `249` files / `8,542` code lines in total.
- Non-example `belay-sqlite-model` (`1,243` non-root files, `68,155` code lines; `68,336` with
  `Belay/Sqlite/Model.lean`) splits into **`19,293` code lines** (`415` modules; **`18,304` code
  lines** after `E-MOD1` removed `16` `Bags` law files) in the `VerifierConformance.Classify`
  import closure and **`~49,000`–`50,000` code lines of metatheory laws** across **`3,111`
  compiled source-written `theorem` declarations**.
- Team-level imports (`33` team directories) contain three non-trivial cyclic SCCs of sizes `18`,
  `5` (`Shared/*`), and `2` (`Values/DateTime`, `Values/Scalar`), with `64.6%` propagation cost.
  Across the `196` most recent Lean-touching commits ending at `af1802c9`, `35.2%` touch `≥ 2`
  model team folders (`7.1%` touch `≥ 4`) and `21.9%` edit
  `packages/belay-sqlite-model/lakefile.toml`.

### 2. Mechanical verification of the 11-concept declaration DAG

`verify_concept_dag.py` partitions all `36,121` non-example kernel declarations (`13,746`
non-internal declarations) across the 11 concept directories of ADR 0036 D2.1 with **0 domain-anchor
shifts** and **0 upward declaration edges** (`typeReferences ∪ bodyReferences`):

| # | Concept | Kernel decls | Non-internal decls | Referenced lower concepts | External module consumers |
| :-: | :--- | ---: | ---: | :--- | ---: |
| 1 | `Bags` | 626 | 287 | none | 216 |
| 2 | `Certificates` | 195 | 77 | `Bags` | 21 |
| 3 | `Values` | 3,266 | 1,911 | `Bags` | 1,037 |
| 4 | `Syntax` | 2,430 | 1,603 | `Values` | 801 |
| 5 | `Catalog` | 840 | 550 | `Values`, `Syntax` | 833 |
| 6 | `Expressions` | 504 | 173 | `Values`, `Syntax` | 380 |
| 7 | `Resolution` | 7,279 | 2,934 | `Values`, `Syntax`, `Catalog`, `Expressions` | 570 |
| 8 | `Query` | 6,444 | 1,725 | `Bags`, `Certificates`, `Values`, `Syntax`, `Catalog`, `Expressions`, `Resolution` | 397 |
| 9 | `Mutation` | 6,214 | 2,104 | `Values`, `Syntax`, `Catalog`, `Expressions`, `Resolution`, `Query` | 232 |
| 10 | `Execution` | 7,821 | 2,036 | `Bags`, `Certificates`, `Values`, `Syntax`, `Catalog`, `Expressions`, `Resolution`, `Query`, `Mutation` | 3 |
| 11 | `Codec` | 502 | 346 | `Values`, `Syntax`, `Catalog`, `Resolution`, `Query`, `Mutation`, `Execution` | 0 |

### 3. `Classify` closure theorem audit and law-module fan-out

- Baseline `Classify`-closure model modules contain **`266` source-written `theorem`s** (`176` in
  `58` modules on the `E-MOD1` pilot tree after `Bags` and `Certificates.Certainty` split).
- Only **`34` source-written `theorem`s** across the entire model (`27` in `Bags.*` and **`7`
  outside `Bags`**: `Certificates.eq_of_perm_of_allEqual`, `Certificates.cut_same`,
  `Output.beq_iff`, `Resolved.compareNormal_eq_iff`, `Resolved.compareNormal_lex`,
  `Resolved.compareRows_lex`, and `Syntax.Expr.same_iff`) are transitively referenced in compiled
  kernel terms by executable definitions or instances in `Classify`'s closure.
- Outside `Bags` and `Certificates.Certainty`, **`137` standalone unreferenced `theorem`s across
  `53` mixed definition-and-law modules** (`Queries.Preparation`: `44`, `Queries.Evaluation`: `21`,
  `Queries.Select`: `13`, `Schema.Ddl`: `11`, `Shared.Execution`: `11`, `Schema.Rows`: `8`,
  `Programs.Clock`: `7`, `Programs.Scripts`: `7`, plus `15` across six smaller teams) sit in the
  `Classify` closure solely because their files mix executable definitions with laws.
- Across all `854` theorem-declaring model modules, a single law module is directly referenced by a
  **median of `1` external model module** (`max: 47`), whereas a coarse concept facade has `216` to
  `1,037` external module consumers — quantifying why direct cross-concept `*Laws` imports inside
  `belay-sqlite-model` avoid wide rebuild cascades when adding new theorems.
