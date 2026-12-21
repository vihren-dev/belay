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
   `--rev`, the 11-concept declaration partition (including move counts, mixed-concept source files,
   slack above lowest dependency-permitted stratum, and proportional code-line sizes), the `Classify`
   closure theorem split, and theorem-reference counts:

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
  into **`19,293` code lines** (`415` modules, containing `266` source-written `theorem`s; the local
  `E-MOD1` tree `uwovltuu` on `d046996a` measured `18,304` code lines / `399` modules after
  replacing `20` reachable `Bags` modules with `4` executable modules — a net reduction of `16`
  reachable `Bags` modules — and splitting `Certificates.Certainty`) inside
  `VerifierConformance.Classify`'s import closure and **`48,862` code lines** (`828` non-root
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

### 2. Mechanical verification and diagnostics of the 11-concept declaration partition

`partition_declarations` clamps each declaration SCC to `max(floor, min(ceiling, seed))`, so `0`
upward declaration edges holds by construction whenever the `93` pinned domain anchors have no
cross-concept cycle (`anchorShifts: []`, `upwardDeclarationEdges: 0`). Every model folder matches
an explicit seed rule in `concept_strata.py` (no silent fallback to `Execution`; unclassified
modules raise `ValueError`):

- **Moves away from explicit folder seeds (`partitionMoves`):** `636` of `13,746` non-internal
  kernel declarations (`!internal` in the pinned exporter, which includes generated recursors and
  excludes private declarations; `4.6%`) move away from their folder seed (`233` lifted, `403`
  lowered). Largest moves: `Mutation → Resolution` (`281`), `Mutation → Execution` (`160`),
  `Mutation → Query` (`56`), `Query → Execution` (`55`), `Execution → Query` (`41`),
  `Query → Resolution` (`22`).
- **Mixed-concept source files:** `96` of `1,236` non-example source files with non-internal kernel
  declarations (`7.8%`: `95` spanning `2` concepts and `1` spanning `3` concepts) hold declarations
  of more than one concept and require manual splitting during concept PRs.
- **Dependency slack (`partitionSlack`):** `8,876` of `13,746` non-internal kernel declarations
  (`64.6%`) have dependencies permitting a lower concept than their assigned stratum (`2,061` of
  `2,130` in `Mutation`, `2,538` of `3,477` in `Resolution`, `1,571` of `1,856` in `Query`).
  Transitive paths between pinned anchors demonstrate `Values < Forms < Expressions < Resolution <
  Query < Mutation < Execution`, `Catalog < Resolution`, and `Bags < Query`; additional edges
  observed after seed assignment place `Bags < Certificates`, `Bags < Values`,
  `Values + Forms < Catalog`, `Certificates < Query`, and `Execution < Codec`, while much of the
  separation—especially `Query < Mutation` and `Certificates` apart from `Bags`—is an explicit
  domain-organization choice.

| # | Concept | Kernel decls | Non-internal decls | Est. code lines | Min files (≤350) | Referenced lower concepts | Cross-concept decl referrers | Cross-concept theorem referrers |
| :-: | :--- | ---: | ---: | ---: | ---: | :--- | ---: | ---: |
| 1 | `Bags` | 626 | 287 | 2,405 | 7 | none | 216 | 65 |
| 2 | `Certificates` | 195 | 77 | 214 | 1 | `Bags` | 21 | 7 |
| 3 | `Values` | 3,266 | 1,911 | 4,107 | 12 | `Bags` | 1,037 | 27 |
| 4 | `Forms` | 2,471 | 1,623 | 656 | 2 | `Values` | 805 | 0 |
| 5 | `Catalog` | 824 | 543 | 371 | 2 | `Values`, `Forms` | 788 | 11 |
| 6 | `Expressions` | 504 | 173 | 410 | 2 | `Values`, `Forms` | 380 | 8 |
| 7 | `Resolution` | 8,110 | 3,477 | 10,216 | 30 | `Values`, `Forms`, `Catalog`, `Expressions` | 543 | 89 |
| 8 | `Query` | 7,001 | 1,856 | 15,160 | 44 | `Bags`, `Certificates`, `Values`, `Forms`, `Catalog`, `Expressions`, `Resolution` | 374 | 101 |
| 9 | `Mutation` | 6,248 | 2,130 | 16,818 | 49 | `Values`, `Forms`, `Catalog`, `Expressions`, `Resolution`, `Query` | 177 | 92 |
| 10 | `Execution` | 6,374 | 1,323 | 17,435 | 50 | `Bags`, `Certificates`, `Values`, `Forms`, `Catalog`, `Expressions`, `Resolution`, `Query`, `Mutation` | 1 | 0 |
| 11 | `Codec` | 502 | 346 | 271 | 1 | `Values`, `Forms`, `Catalog`, `Resolution`, `Query`, `Mutation`, `Execution` | 0 | 0 |

- **Intra-concept coupling inside the four large concepts:** Within `Resolution`, `Query`,
  `Mutation`, and `Execution`, sibling topic areas have two-way kernel references (for example,
  `Writes ↔ ForeignKeys ↔ Triggers ↔ Ddl` in `Mutation`, `Scope ↔ Select ↔ Write` in `Resolution`,
  `Eval ↔ Calm ↔ Steps` in `Query`, and `State ↔ Dispatch ↔ Frame ↔ Claims` in `Execution`),
  confirming that topic subdirectories inside a large concept (other than `Query/Finders/` and
  `<Concept>/Internal/`) are navigation groupings rather than enforced sub-strata.

### 3. `Classify` closure theorem audit and theorem-reference counts

- Baseline `Classify`-closure model modules contain **`266` source-written `theorem`s** (`176` in
  `58` modules on the local `E-MOD1` tree `uwovltuu` after `Bags` and `Certificates.Certainty` split).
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
  prerequisite theorems that will reside in `<C>.Exec` or `<C>`) number `0` (`Forms`, `Execution`), `7`
  (`Certificates`), `8` (`Expressions`), `11` (`Catalog`), `27` (`Values`), `65` (`Bags`), `89`
  (`Resolution`), `92` (`Mutation`), and `101` (`Query`) across the 10 core concepts (and total
  cross-concept declaration referrers span `1` to `1,037`). Exact module-rebuild differences between
  coarse concept facades and direct `*Laws` imports are not simulated by this static reference count
  and will be measured on the converted layout.
