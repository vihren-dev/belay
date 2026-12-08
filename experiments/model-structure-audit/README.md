# Structural and declaration-graph audit for ADR 0036

Date: 2026-12-08. Audience: designers and reviewers of [ADR 0036](../../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
Status: complete local analysis on single immutable revision
`c26a6d5501888763313b95ec67816c54b18235eb` (change `lulouznq`, matching both the latest recorded
milestone in `docs/development/lean-simplification-goal.md` and, byte for byte across all `1,482`
compiled model modules, `/nix/store/cbl487cbm7941rq9vqzsspn3dh6d57fh-belay-sqlite-model-0.1.0`;
[E-MOD1](../bags-module-pilot/REPORT.md) ran on the immediately preceding snapshot `d046996a`, which
had `96,547` package code lines / `76,708` model code lines, `4` lines fewer). Both scripts
materialize `--rev` directly via `git archive`, and `verify_concept_dag.py` checks both the
export-time `sourceHash` (`hash source.crlfToLf`) and byte-for-byte file equality between every
exported `Belay.Sqlite.Model.*` module in `--deps` and `--rev`. These figures are source-structure
measurements, not product-trust evidence in the sense of ADR 0011.

## Reproduction

1. Run the source, directory-cycle, and commit-history audit at `c26a6d55` (`lulouznq`):

   ```bash
   python3 experiments/model-structure-audit/structural_audit.py \
     --rev c26a6d5501888763313b95ec67816c54b18235eb \
     --out experiments/model-structure-audit/raw/structural-audit.json
   ```

2. Export the compiled kernel constant graph of `packages/belay-sqlite-model` at `c26a6d55` with
   `tools/theorem_dependency_exporter.lean` against `/nix/store/cbl487cbm7941rq9vqzsspn3dh6d57fh-belay-sqlite-model-0.1.0`
   (or `.lake/build/lib/lean` built at `c26a6d55`), then verify byte-for-byte source identity with
   `--rev`, the 11-concept declaration partition, the `Classify` closure theorem split, and
   theorem-reference counts:

   ```bash
   python3 experiments/model-structure-audit/verify_concept_dag.py \
     --rev c26a6d5501888763313b95ec67816c54b18235eb \
     --deps /tmp/model_decl_deps.json \
     --out experiments/model-structure-audit/raw/concept-dag-audit.json
   ```

## Key findings (`raw/structural-audit.json`, `raw/concept-dag-audit.json`)

### 1. Package sizes, examples, and `Classify`-closure split (`c26a6d55` / `cbl487cb`)

- `packages/` holds `1,896` `.lean` files (`96,551` `scc 3.7.0` code lines; `154,115` physical
  lines, of which `39,928` comment lines and `17,636` blank lines form `57,564` lines or `37.4%`,
  and `10,944` non-blank lines are structural header/wrapper lines, `11.3%`). `tests/` holds `364`
  `.lean` files (`24,203` code lines).
- `packages/belay-sqlite-model` (`1,483` files, `76,712` code lines) has median `46` code lines and
  `4` declarations per file (`35.3%` declare `≤ 2` items). Excluding example files, `210` distinct
  non-generic stems are split across `≥ 2` subdirectories (`438` files; `286` stems / `611` files
  when `*Examples` stems are included).
- Production example modules (`is_example_module` in `tests/test_model_package.py`) total `239`
  files (`8,376` code lines) in `belay-sqlite-model` (`238` `*Examples.lean` files including the `2`
  `Queries/Fixtures/*` files, plus `Values/Json/ExampleSupport.lean`, `19` code lines) and `10`
  files (`166` code lines) in `verifier-conformance` (`7` `*Examples.lean` files plus `3`
  `#guard`-only `QueryOutputs.lean` files), or `249` files / `8,542` code lines in total.
- Non-example `belay-sqlite-model` (`1,243` non-root files, `68,155` code lines; `68,336` code lines
  including the `181`-code-line `Belay/Sqlite/Model.lean` root, so `68,336 + 8,376 = 76,712`) splits
  into **`19,293` code lines** (`415` modules, containing `266` source-written `theorem`s; `E-MOD1`
  on `d046996a` measured `18,304` code lines / `399` modules after replacing `20` reachable `Bags`
  modules with `4` executable modules — a net reduction of `16` reachable `Bags` modules — and
  splitting `Certificates.Certainty`)
  inside `VerifierConformance.Classify`'s import closure and **`48,862` code lines** (`828` non-root
  modules) outside `Classify`'s import closure (comprising metatheory law modules alongside
  non-classifier executable modules such as `Belay.Sqlite.Model.Finders` certificate searchers like
  `ExpressionRoot.findCertificate`). Across all `1,243` non-example modules there are **`3,111`
  compiled source-written `theorem` declarations** (`2,845` outside the `415` `Classify`-closure
  modules and `266` inside).
- Team-level imports (`33` team directories) contain three non-trivial cyclic SCCs of sizes `18`,
  `5` (`Shared/*`), and `2` (`Values/DateTime`, `Values/Scalar`), with `64.6%` propagation cost.
  Across the `196` most recent Lean-touching commits ending at `c26a6d55`, `35.2%` touch `≥ 2`
  model team folders (`7.1%` touch `≥ 4`) and `21.9%` edit
  `packages/belay-sqlite-model/lakefile.toml`.

### 2. Mechanical verification of the 11-concept declaration DAG

`verify_concept_dag.py` partitions all `36,121` non-example kernel declarations (`13,746`
non-internal declarations) across the 11 concept directories of ADR 0036 D2.1, checking `93`
pinned domain anchors with **0 domain-anchor shifts** and **0 upward declaration edges**
(`typeReferences ∪ bodyReferences`):

| # | Concept | Kernel decls | Non-internal decls | Referenced lower concepts | Cross-concept decl referrers | Cross-concept theorem referrers |
| :-: | :--- | ---: | ---: | :--- | ---: | ---: |
| 1 | `Bags` | 626 | 287 | none | 216 | 65 |
| 2 | `Certificates` | 195 | 77 | `Bags` | 21 | 7 |
| 3 | `Values` | 3,266 | 1,911 | `Bags` | 1,037 | 27 |
| 4 | `Syntax` | 2,471 | 1,623 | `Values` | 805 | 0 |
| 5 | `Catalog` | 824 | 543 | `Values`, `Syntax` | 788 | 11 |
| 6 | `Expressions` | 504 | 173 | `Values`, `Syntax` | 380 | 8 |
| 7 | `Resolution` | 7,375 | 2,949 | `Values`, `Syntax`, `Catalog`, `Expressions` | 555 | 69 |
| 8 | `Query` | 6,444 | 1,725 | `Bags`, `Certificates`, `Values`, `Syntax`, `Catalog`, `Expressions`, `Resolution` | 397 | 108 |
| 9 | `Mutation` | 6,211 | 2,100 | `Values`, `Syntax`, `Catalog`, `Expressions`, `Resolution`, `Query` | 228 | 99 |
| 10 | `Execution` | 7,703 | 2,012 | `Bags`, `Certificates`, `Values`, `Syntax`, `Catalog`, `Expressions`, `Resolution`, `Query`, `Mutation` | 3 | 0 |
| 11 | `Codec` | 502 | 346 | `Values`, `Syntax`, `Catalog`, `Resolution`, `Query`, `Mutation`, `Execution` | 0 | 0 |

### 3. `Classify` closure theorem audit and theorem-reference counts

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
- Across all `854` theorem-declaring model modules today, an individual theorem-declaring module is
  referenced by a **median of `1` external model module** (`max: 47`), whereas the current model
  modules containing cross-concept references to a concept's source-written theorems (including
  prerequisite theorems that will reside in `<C>.Exec`) number `0` (`Syntax`, `Execution`), `7`
  (`Certificates`), `8` (`Expressions`), `11` (`Catalog`), `27` (`Values`), `65` (`Bags`), `69`
  (`Resolution`), `99` (`Mutation`), and `108` (`Query`) across the 10 core concepts (and total
  cross-concept declaration referrers span `3` to `1,037`). Exact module-rebuild differences between
  coarse concept facades and direct `*Laws` imports are not simulated by this static reference count
  and will be measured on the converted layout.
