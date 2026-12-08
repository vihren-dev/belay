# Structural and declaration-graph audit for ADR 0036

Date: 2026-12-08. Audience: designers and reviewers of [ADR 0036](../../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
Status: complete local analysis on immutable revision `d046996af834ce94caed2f52c066030609252a81`
(`d046996a`, the exact revision on which [E-MOD1](../bags-module-pilot/REPORT.md) and compiled model
derivation `/nix/store/cbl487cbm7941rq9vqzsspn3dh6d57fh-belay-sqlite-model-0.1.0` were built; the
later milestone `lulouznq` in `docs/development/lean-simplification-goal.md` adds `+4` package code
lines to `96,551` / `121,326`). Both scripts materialize `--rev` directly via `git archive` (and
`verify_concept_dag.py` reads model `.lean` files from the immutable `"source"` paths inside
`--deps`), so neither script depends on the checked-out working tree. These figures are
source-structure measurements, not product-trust evidence in the sense of ADR 0011.

## Reproduction

1. Run the source, directory-cycle, and commit-history audit at `d046996a`:

   ```bash
   python3 experiments/model-structure-audit/structural_audit.py \
     --rev d046996af834ce94caed2f52c066030609252a81 \
     --out experiments/model-structure-audit/raw/structural-audit.json
   ```

2. Export the compiled kernel constant graph of `packages/belay-sqlite-model` at `d046996a` with
   `tools/theorem_dependency_exporter.lean` against `/nix/store/cbl487cbm7941rq9vqzsspn3dh6d57fh-belay-sqlite-model-0.1.0`
   (or `.lake/build/lib/lean` built at `d046996a`), then verify the 11-concept declaration
   partition, the `Classify` closure theorem split, and law-module fan-out:

   ```bash
   python3 experiments/model-structure-audit/verify_concept_dag.py \
     --rev d046996af834ce94caed2f52c066030609252a81 \
     --deps /tmp/model_decl_deps.json \
     --out experiments/model-structure-audit/raw/concept-dag-audit.json
   ```

## Key findings (`raw/structural-audit.json`, `raw/concept-dag-audit.json`)

### 1. Package sizes, examples, and `Classify`-closure split (`d046996a` / `cbl487cb`)

- `packages/` holds `1,896` `.lean` files (`96,547` `scc 3.7.0` code lines on `d046996a`; `96,551`
  at milestone `lulouznq`; `154,086` physical lines, of which `39,905` comment lines and `17,634`
  blank lines form `57,539` lines or `37.3%`, and `10,943` non-blank lines are structural
  header/wrapper lines, `11.3%`). `tests/` holds `364` `.lean` files (`24,203` code lines).
- `packages/belay-sqlite-model` (`1,483` files, `76,708` code lines) has median `46` code lines and
  `4` declarations per file (`35.3%` declare `≤ 2` items). Excluding example files, `210` distinct
  non-generic stems are split across `≥ 2` subdirectories (`438` files; `286` stems / `611` files
  when `*Examples` stems are included).
- Production example modules (`is_example_module` in `tests/test_model_package.py`) total `239`
  files (`8,376` code lines) in `belay-sqlite-model` (`238` `*Examples.lean` files including the `2`
  `Queries/Fixtures/*` files, plus `Values/Json/ExampleSupport.lean`, `19` code lines) and `10`
  files (`166` code lines) in `verifier-conformance` (`7` `*Examples.lean` files plus `3`
  `#guard`-only `QueryOutputs.lean` files), or `249` files / `8,542` code lines in total.
- Non-example `belay-sqlite-model` (`1,243` non-root files, `68,155` code lines; `68,332` with the
  `177`-code-line `Belay/Sqlite/Model.lean` root) splits into **`19,293` code lines** (`415`
  modules, containing `266` source-written `theorem`s; **`18,304` code lines / `399` modules** after
  `E-MOD1` removed `16` `Bags` law files) inside `VerifierConformance.Classify`'s import closure and
  **`48,862` code lines** (`828` non-root modules) outside `Classify`'s import closure (comprising
  metatheory law modules alongside non-classifier executable modules such as
  `Belay.Sqlite.Model.Finders` certificate searchers like `ExpressionRoot.findCertificate`). Across
  all `1,243` non-example modules there are **`3,111` compiled source-written `theorem`
  declarations** (`2,845` outside the `415` `Classify`-closure modules and `266` inside).
- Team-level imports (`33` team directories) contain three non-trivial cyclic SCCs of sizes `18`,
  `5` (`Shared/*`), and `2` (`Values/DateTime`, `Values/Scalar`), with `64.6%` propagation cost.
  Across the `196` most recent Lean-touching commits ending at `d046996a`, `35.2%` touch `≥ 2`
  model team folders (`7.1%` touch `≥ 4`) and `23.0%` edit
  `packages/belay-sqlite-model/lakefile.toml`.

### 2. Mechanical verification of the 11-concept declaration DAG

`verify_concept_dag.py` partitions all `36,121` non-example kernel declarations (`13,746`
non-internal declarations) across the 11 concept directories of ADR 0036 D2.1, checking `70`
pinned domain anchors with **0 domain-anchor shifts** and **0 upward declaration edges**
(`typeReferences ∪ bodyReferences`):

| # | Concept | Kernel decls | Non-internal decls | Referenced lower concepts | Cross-concept decl consumers | Cross-concept law consumers |
| :-: | :--- | ---: | ---: | :--- | ---: | ---: |
| 1 | `Bags` | 626 | 287 | none | 216 | 65 |
| 2 | `Certificates` | 195 | 77 | `Bags` | 21 | 7 |
| 3 | `Values` | 3,266 | 1,911 | `Bags` | 1,037 | 27 |
| 4 | `Syntax` | 2,430 | 1,603 | `Values` | 801 | 0 |
| 5 | `Catalog` | 840 | 550 | `Values`, `Syntax` | 833 | 11 |
| 6 | `Expressions` | 504 | 173 | `Values`, `Syntax` | 380 | 8 |
| 7 | `Resolution` | 7,279 | 2,934 | `Values`, `Syntax`, `Catalog`, `Expressions` | 570 | 70 |
| 8 | `Query` | 6,444 | 1,725 | `Bags`, `Certificates`, `Values`, `Syntax`, `Catalog`, `Expressions`, `Resolution` | 397 | 108 |
| 9 | `Mutation` | 6,214 | 2,104 | `Values`, `Syntax`, `Catalog`, `Expressions`, `Resolution`, `Query` | 232 | 99 |
| 10 | `Execution` | 7,821 | 2,036 | `Bags`, `Certificates`, `Values`, `Syntax`, `Catalog`, `Expressions`, `Resolution`, `Query`, `Mutation` | 3 | 0 |
| 11 | `Codec` | 502 | 346 | `Values`, `Syntax`, `Catalog`, `Resolution`, `Query`, `Mutation`, `Execution` | 0 | 0 |

### 3. `Classify` closure theorem audit and law-module fan-out

- Baseline `Classify`-closure model modules contain **`266` source-written `theorem`s** (`176` in
  `58` modules on the `E-MOD1` pilot tree after `Bags` and `Certificates.Certainty` split).
- Only **`34` source-written `theorem`s** across the entire model (`27` in `Bags.*` and **`7`
  outside `Bags`**: `Certificates.eq_of_perm_of_allEqual`, `Certificates.cut_same`,
  `Output.beq_iff`, `Resolved.compareNormal_eq_iff`, `Resolved.compareNormal_lex`,
  `Resolved.compareRows_lex`, and `Syntax.Expr.same_iff`) are transitively referenced in compiled
  kernel terms by executable definitions or instances in `Classify`'s closure.
- Outside `Bags` and `Certificates.Certainty`, **`137` standalone unreferenced `theorem`s across
  `53` `Classify`-closure modules** (`Queries.Preparation`: `44`, `Queries.Evaluation`: `21`,
  `Queries.Select`: `13`, `Schema.Ddl`: `11`, `Shared.Execution`: `11`, `Schema.Rows`: `8`,
  `Programs.Clock`: `7`, `Programs.Scripts`: `7`, plus `15` across six smaller teams) comprise:
  - **`2` theorem-only modules (`4` theorems):** `Belay.Sqlite.Model.Programs.Scripts.SqlCounted`
    (`3` theorems) and `Belay.Sqlite.Model.Queries.Preparation.ConditionalCreation` (`1` theorem),
    which declare zero non-theorem definitions or instances and leave `Classify`'s closure when
    their executable importers import the underlying definition modules directly; and
  - **`51` mixed definition-and-theorem modules (`133` theorems)**, which require splitting
    standalone theorems into `*Laws.lean`.
- Across all `854` theorem-declaring model modules, a single law module is directly referenced by a
  **median of `1` external model module** (`max: 47`), whereas cross-concept law consumers of the
  10 core concepts span `0` (`Syntax`, `Execution`), `7` (`Certificates`), `8` (`Expressions`),
  `11` (`Catalog`), `27` (`Values`), `65` (`Bags`), `70` (`Resolution`), `99` (`Mutation`), and
  `108` (`Query`) model modules (and total cross-concept declaration consumers span `3` to `1,037`)
  — quantifying why direct cross-concept `*Laws` imports inside `belay-sqlite-model` avoid wide
  rebuild cascades when adding new theorems to law-producing concepts.
