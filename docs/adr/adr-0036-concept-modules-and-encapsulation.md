# ADR 0036: Concept modules and Lean module boundaries

Date: 2026-12-07; amended 2026-12-08 after two external reviews.
Status: ACCEPTED by the owner on 2026-12-07 (amendments accepted on 2026-12-08).
Audience: designers and reviewers.
Evidence (local analysis, not evidence in the sense of ADR 0011):
- The reproducible structural and compiled-declaration audit on single immutable revision
  `c26a6d5501888763313b95ec67816c54b18235eb` (change `lulouznq`, matching both the latest recorded
  milestone in `docs/development/lean-simplification-goal.md` and, byte for byte across all `1,482`
  compiled model modules, `/nix/store/cbl487cbm7941rq9vqzsspn3dh6d57fh-belay-sqlite-model-0.1.0`),
  archived in [experiments/model-structure-audit/README.md](../../experiments/model-structure-audit/README.md)
  with scripts and raw outputs under `experiments/model-structure-audit/raw/`.
- The `Bags` module-system pilot `E-MOD1` (from the unmerged local tree `uwovltuu` on the preceding
  snapshot `d046996a`, which had `96,547` package code lines / `76,708` model code lines — `4` lines
  fewer than `c26a6d55` — archived in [REPORT.md](../../experiments/bags-module-pilot/REPORT.md) and
  [FRICTION.md](../../experiments/bags-module-pilot/FRICTION.md) with raw outputs under
  `experiments/bags-module-pilot/raw/`).
- The second external review's local pilot measurements (P2–P6 on `c26a6d55` and the local `E-MOD1`
  tree `uwovltuu`; cited below with explicit local-tree attribution where not reproduced by the
  archived scripts of this PR).

Related: [ADR 0006](adr-0006-model-boundary-and-execution-levels.md),
[ADR 0010](adr-0010-lake-builds-and-artifact-cache.md),
[ADR 0011](adr-0011-product-trust-and-development-integrity.md),
[ADR 0013](adr-0013-model-structure.md),
[ADR 0016](adr-0016-model-and-surface.md) ("Deferred, with their triggers"),
[ADR 0034](adr-0034-bag-results.md),
[ADR 0035](adr-0035-composable-bag-results.md),
[the simplification goal](../development/lean-simplification-goal.md),
[the review checklist](../development/review-checklist.md) (R4, R12, R15, R18, R19, R20), and the
[2026-11-10 ownership reorganization](../../plans/20261110-ownership-reorganization.task.md).

## Overview

On `c26a6d55` (`lulouznq`), the Lean packages of this repository hold 1,896 `.lean` files (`96,551`
`scc` code lines), plus 364 Lean test files (`24,203` code lines). Two rules produced this layout: a
limit of 200 physical lines per file (`AGENTS.md`, `review-checklist.md` R12) together with
mandatory Verso plain-words docstrings (comments and blank lines together account for `37.4%` of
physical lines in `packages/`: `39,928` comment lines and `17,636` blank lines out of `154,115`),
and the reorganization of 2026-11-10 into 7 organizational divisions and 28 teams.

The result has four measured costs today (`experiments/model-structure-audit/raw/` on `c26a6d55`):

1. **Micro-files and split clones.** The median file in `packages/belay-sqlite-model` has 46 code
   lines and 4 declarations (`35.3%` of files declare at most 2 items). Excluding example files,
   210 distinct non-generic file stems appear in 2 to 5 subdirectories of `belay-sqlite-model`,
   covering 438 files (`35.2%` of non-example model files; 286 stems / 611 files when `*Examples`
   stems are included). Structural header and wrapper lines (`import`, `namespace`, `end`, `open`,
   `set_option`, `variable`, `section`) consume `10,944` code lines (`11.3%` of `packages/`).
2. **Broken division order and cross-folder edits.** Upward imports across divisions tie 18 of the
   33 team directories in `belay-sqlite-model` into one cyclic strongly connected component;
   `Shared/*` forms a 5-directory cycle and `Values/DateTime` with `Values/Scalar` forms a 2-team
   cycle (`64.6%` team-directory propagation cost). Across the 196 most recent Lean-touching
   commits ending at `c26a6d55`, `35.2%` touch at least 2 model team folders (`7.1%` touch at
   least 4; an earlier draft's `59.2%` counted all-package directories across a different window)
   and `21.9%` edit the `1,476`-entry `globs` manifest (`83.8 KB`) in
   `packages/belay-sqlite-model/lakefile.toml`.
3. **Wide internal exposure and slow model proof-edit rebuilds.** In core model folders, `54%` to
   `96%` of internal files are imported directly from other folders (`24` of `37` by name in
   `Bags`). In `E-MOD1` (local tree `uwovltuu` on `d046996a`), editing one tactic step in
   `Bags/CanonicalLaws.lean` rebuilt `329` model modules (`346.3` CPU seconds).
4. **Examples inside the production libraries.** `packages/belay-sqlite-model` builds 239 example
   modules (`8,376` `scc` code lines: 238 `*Examples.lean` files including the 2 shared fixture
   files in `Queries/Fixtures/`, `65` code lines, plus `Values/Json/ExampleSupport.lean`, `19` code
   lines) as part of the library, and `packages/verifier-conformance` builds 10 example files
   (`166` code lines: 7 `*Examples.lean` files, `135` lines, plus 3 `#guard`-only
   `QueryOutputs.lean` files, `31` lines).

On `c26a6d55`, non-example `belay-sqlite-model` (`1,243` non-root files, `68,155` code lines;
`68,336` code lines including the `181`-code-line `Belay/Sqlite/Model.lean` root, so
`68,336 + 8,376 = 76,712`) splits into **`19,293` code lines** (`415` modules, containing `266`
source-written `theorem`s; the local `E-MOD1` tree `uwovltuu` on `d046996a` measured `18,304` code
lines / `399` modules after replacing `20` reachable `Bags` modules with `4` executable modules — a
net reduction of `16` reachable `Bags` modules — and splitting `Certificates.Certainty`) inside the
`VerifierConformance.Classify` import closure and **`48,862` code lines** (`828` non-root modules)
outside `Classify`'s import closure (comprising metatheory law modules alongside non-classifier
executable modules such as `Belay.Sqlite.Model.Finders` certificate searchers like
`ExpressionRoot.findCertificate`), with **`3,111` compiled source-written `theorem` declarations**
across all `1,243` non-example modules (`2,845` outside the `415` `Classify`-closure modules and
`266` inside). By declaration role on `c26a6d55` (local review pilot P6), those `68,336` model code
lines divide into **`14,048` theorem-statement lines (`20.6%`)**, **`28,892` proof lines
(`42.3%`)**, and **`25,396` other code lines (`37.2%`)** (`312` longest proofs = `12,299` proof
lines, `42.6%` of all proof lines; median proof `5` lines; `1,238` proofs `≤ 3` lines).

This restructure's expected line reduction is **`~3,900` code lines in `belay-sqlite-model`**
(`~5,100` to `5,500` across all `packages/`, `5.3%–5.7%`, out of `121,326` maintained lines against
the `45,000`-line goal), and this ADR makes no claim of progress toward `45,000` beyond that
structural boilerplate savings. Its primary goals are **structural comprehension, acyclicity,
incremental build isolation, and machine-verified module boundaries**.

This ADR replaces the division-and-team directories with domain-concept directories (with explicit
internal sub-structure for the four large concepts and existing declaration names fixed), raises the
`.lean` file limit to `350` `scc` code lines with merged namespace blocks, moves the 249 example
modules into a standalone Lake package under `tests/model/` cached by Nix, gives each core model
concept `<Concept>` and `<Concept>.Exec` facades for external callers and executable strata while
allowing direct cross-concept `*Laws` imports inside the model, auto-syncs `lakefile.toml` `globs`
in Slice 1, adopts Lean 4.34.1's `module` system bottom-up across `belay-sqlite-model` and
`verifier-conformance` with **hidden bodies by default and `import all` in same-concept `*Laws`
files**, gates every per-concept restructure PR on cacheable Nix **type + proof-erased value
fingerprints**, and adds a Slice 1 audit check for unreached laws to feed separate follow-up
deletion PRs.

## Context

### 1. Measurements on the repository (`c26a6d55` / `cbl487cb`, change `lulouznq`)

| Measure | Value |
| --- | ---: |
| `.lean` files / `scc 3.7.0` code lines in `packages/belay-sqlite-model` | 1,483 / 76,712 |
| `.lean` files / code lines in `packages/belay` (`347` module and tool files + `lakefile.lean`) | 348 / 16,705 |
| `.lean` files / code lines in `packages/belay-sqlite-text` (including `lakefile.lean`) | 33 / 1,945 |
| `.lean` files / code lines in `packages/verifier-conformance` | 30 / 1,055 |
| `.lean` files / code lines in `packages/public-doc-tools` | 2 / 134 |
| **Total `.lean` files / code lines in `packages/`** | **1,896 / 96,551** |
| Structural lines (`import`, `namespace`, `end`, `open`, `set_option`, `variable`, `section`) in `packages/` | 10,944 (`11.3%`) |
| Comment (`39,928`) and blank (`17,636`) lines in `packages/` (`154,115` physical lines) | 57,564 (`37.4%`) |
| Non-example duplicate stems split across `≥ 2` subdirectories in `belay-sqlite-model` (with `*Examples`) | 210 stems / 438 files (286 / 611) |
| Example modules / code lines in `belay-sqlite-model` (`238` `*Examples.lean` incl. `2` `Queries/Fixtures`, + `1` `ExampleSupport.lean`) | 239 / 8,376 |
| Example modules / code lines in `verifier-conformance` (`7` `*Examples.lean` / `135` lines + `3` `QueryOutputs.lean` / `31` lines) | 10 / 166 |
| `Belay/Sqlite/Model.lean` root file / code lines (direct imports: `181`) | 1 / 181 |
| Non-example `belay-sqlite-model` non-root files / code lines (`68,336` including `Belay/Sqlite/Model.lean`) | 1,243 / 68,155 |
| Role breakdown of `68,336` model code lines (local review pilot P6): statements / proofs / other | 14,048 (`20.6%`) / 28,892 (`42.3%`) / 25,396 (`37.2%`) |
| `Classify` closure model files / code lines (`266` baseline theorems; local `E-MOD1` tree `uwovltuu` measured `399 / 18,304`, `−16` net `Bags` modules) | 415 / 19,293 |
| Non-example model files / code lines outside `Classify` closure (laws + non-`Classify` executable code such as `Finders`) | 828 / 48,862 |
| Compiled source-written `theorem` declarations across the `1,243` non-example model files (`2,845` outside + `266` inside `Classify` closure) | 3,111 |
| Unreached non-example theorems across downstream packages, examples, tests, docs, and attributes (local review pilot P5 on `uwovltuu`) | 601 theorems / 7,186 lines (`16.8%` of theorem lines) |
| Ad-hoc `roots` / explicit `globs` in `packages/belay-sqlite-model/lakefile.toml` | 34 / 1,476 |

Core SQLite concepts are split between an anemic `Shared/` data division (`69` files holding types
used by more than one division) and multiple operational divisions. For example, `SqlAdvance.lean`
(`143` physical lines in total: `61`, `32`, and `50`) is divided across
`Shared/Execution/SqlAdvance.lean`, `Schema/Dispatch/SqlAdvance.lean` and
`Programs/Scripts/SqlAdvance.lean`, all in `namespace Belay.Sqlite.Model`. Recursive subquery
evaluation lives in `Schema/Dispatch` while query evaluation and bag-step proofs live in
`Queries/Evaluation` and `Queries/Steps`.

Existing 2026-11-10 team directories mix dependency strata internally and therefore cannot map
whole-directory-by-directory into an acyclic order: value operator and function tags (`Operators`,
`ScalarFunction`, `DateFunction`, `JsonFunction`), `Counters`, and `Value.compare` / `RowOrder` sit
inside `Shared/Resolved` and `Shared/Execution`; `CatalogTable` `CHECK` and generated-column
definitions (`Shared/Catalog/Checks`) store `Resolved.Expr` (`Shared/Resolved/ResolvedExprForm`);
`Queries/Evaluation` holds resolver files (`InsertCells`, `ResolveCallsBelow`) while
`Queries/Preparation` holds query-calm laws (`CountSelectResolution`, `SelectColumnResolution`);
`Schema/Columns` and `Schema/Rows` combine base table/row predicates with `ALTER TABLE ADD COLUMN`,
`PRAGMA integrity_check`, `PRAGMA foreign_key_check`, and script-frame laws; and
`Frontend/Codecs/Codec` imports `Lean`, `Shared/Resolved/Context`, and
`Shared/Execution/SqlExecution`.

Five files in `packages/belay-sqlite-model` outside the structural closure of
`tests/test_model_ownership.py` import `Lean` modules: `Frontend/Codecs/Codec.lean`,
`Frontend/Codecs/StatementAttr.lean` (defining `@[statement_arms]` for `resolveStatement`
equations in `Schema/Ddl/StatementArms` and `Schema/Dispatch/StatementArms`),
`Frontend/Codecs/TracedAttr.lean` (defining `@[traced_drop]` and `@[traced_arms]` for
`Queries/Preparation/Traced`), `Values/Json/Resolution.lean` (for `Belay.Sqlite.Model.Codec`), and
`Programs/Scripts/StepRuleAttr.lean` (`register_simp_attr step_rule`). Every other file of the
model package imports only `Belay.Sqlite.Model.*` and `Init`.

### 2. Findings from the `E-MOD1` pilot (`uwovltuu` on `d046996a`) and review pilots (P2–P4)

Experiment `E-MOD1` (from the local tree `uwovltuu` on `d046996a`, where `packages/` totaled
`96,547` code lines) consolidated `Belay/Sqlite/Model/Bags` (`37` implementation files and `1`
example file, `2,541` code lines including the `Bags.lean` facade) under Lean `v4.34.1`'s `module`
system at a `220`-code-line cap, moved `BagExamples.lean` to `tests/model/Bags/BagExamples.lean`,
and migrated all 33 external importers across `belay-sqlite-model` and `verifier-conformance`:

| Pilot measurement (`E-MOD1`, Run 2 on local tree `uwovltuu` / `d046996a`) | Before | After |
| --- | ---: | ---: |
| `Bags` files in `belay-sqlite-model` (excluding `BagExamples`) | 37 | 14 |
| `Bags` code lines (`scc`), like for like (`2,441 + 76` moved in → `2,378`) | 2,517 | 2,378 (`−139`, `−5.5%`) |
| Structural lines in `Bags` (`namespace`, `variable`, `import`, `section`) | 295 | 157 (`−46.8%`) |
| Non-facade `Bags` modules imported from outside `Bags` | 24 of 37 (`65%`) | 1 of 13 (`Bags.Exec`) |
| Exported `.olean` bytes of `Bags` | 8,109,424 | 1,458,040 (`18%`; `+ 5.45 MB` `.olean.private`) |
| `Bags` modules in `Classify` closure (`VerifierConformance.Tooling.Conformance.Classify`) | 20 (with laws) | 4 (`Exec`, `Defs`, `Choices`, `Eval`; 0 law files) |
| `Bags` public `.olean` bytes in `Classify` closure | 5,163,848 | 635,920 (`−88%`) |
| Clean `Classify` build, CPU seconds (426 → 410 first-party modules) | 312.1 s | 307.1 s (no material speedup) |
| Corpus verdicts (`just dev-verdict`, 62 corpora) | 5,822 AGREE / 0 DISAGREE | 5,822 AGREE / 0 DISAGREE |
| `Bags` modules rebuilt after 1 proof-body edit (`Bags` is a leaf; baseline was already 2) | 2 (36 replayed) | 1 (13 replayed; `Bags.lean` replayed) |
| Total model modules rebuilt (plain external importers) after 1 proof-body edit | 329 (`346.3` CPU s) | 356 (`371.2` CPU s) |

Six technical rules emerged from `E-MOD1` and the follow-up review pilots (local pilots P2–P4):

1. **`220` code lines still forces cap-driven splits.** Declaration bodies in `Bags` occupy `2,216`
   code lines (`443` executable, `324` internal helpers, `1,449` laws). At `220` lines per file, 7
   of the 12 implementation files landed at `216` to `220` lines across 7 separate law files. Under
   role separation at `≤ 350` code lines per file (`443` executable lines needing at least `2`
   files, `324` internal lines needing `1`, `1,449` law lines needing at least `5`, plus the `2`
   facades `Bags.lean` and `Bags/Exec.lean`), the arithmetic lower bound for `Bags` is **`10`
   files** (instead of `14`), leaving the final count at or above `10` to topic cohesion during
   consolidation.
2. **Mechanical file concatenation loses lines; namespace merging saves `5.5%`.** Against the
   transfer-adjusted baseline of `2,517` code lines (`2,441 + 76` moved in), Run 1 concatenated
   files without merging `namespace` and `variable` blocks and grew by `+69` code lines (`+2.7%`;
   `2,586` lines). Run 2 opened each namespace once per file and deleted `139` code lines in `Bags`
   (`−5.5%`, or `5.7%` of `2,441`; `162` lines total across all files), projecting **`~3,900` lines
   in `belay-sqlite-model`** and **`~5,100` to `5,500` genuinely deleted code lines** (`5.3%–5.7%`)
   across all `packages/`.
3. **Plain importers defeat `module` boundaries; hidden bodies + `import all` extend replay to
   definition bodies.** A plain (non-`module`) Lean file can reference `public` declarations of a
   privately imported internal module, can unfold non-exposed `public def` bodies, and is rebuilt by
   Lake after every proof edit below it. Between `module` files inside `Bags`, editing a theorem
   *proof body* rebuilt `1` module and replayed `13`. Moreover, local review pilot P4 demonstrated
   on a 5-file Lean `v4.34.1` `module` probe that editing the body of a **non-exposed** `public def`
   rebuilds only its defining module and the same-concept law file using `import all`, while
   **replaying downstream `module` importers**; by contrast, blanket `@[expose]` rebuilds every
   importer on any body edit. Because a `module` file cannot import a plain file, `module` adoption
   in a package must proceed bottom-up.
4. **Type definitions in `Defs` need `@[expose]`; `Choices`/`Eval` can hide bodies via `import
   all`.** Without `@[expose]`, `Bags/Defs.lean` fails compilation on the `Monad` instance of `ND`
   and `Quotient` operations whose types are unfolded in downstream signatures. However, local review
   pilot P4 on the `E-MOD1` tree showed that `Bags/Choices` and `Bags/Eval` build **without
   `@[expose]`** when `Bags`'s `9` law and internal files use `import all` and `3` theorems switch
   from `:= rfl` to `:= by rfl` (a bare term `rfl` needs exposed bodies), with all four packages
   building (`4,083` Lake jobs). Because downstream concepts are still plain files in that pilot,
   converting later concepts to `module` will identify the exact narrow set of definitions that
   higher concepts must reduce via `decide`, `rfl`, `simp`, or Verso `{assert}` and therefore keep
   explicitly `@[expose]`.
5. **Two repository tools required small updates for `module` files.** `PublicDocInventory` loads
   modules at `.private` level and reported `public` helpers of privately imported `Internal`
   modules as undocumented API until it tracked exported (`isExported`) import paths (`+38` lines
   across `PublicDocInventory.lean` and `tools/public_doc_*.py`, plus a single-pass module-index
   bucket fixing a 180 s timeout; `7,360 / 7,360` checks pass). `ProofCost` found `0` theorems in
   `module` files until its reader loaded `.olean`, `.olean.server`, and `.olean.private` (`+10`
   lines in `ProofCostModuleData.lean`). Direct heartbeat collection *inside* a `module` file is
   blocked while `Belay.Sqlite.Tooling.ProofCost.ProofCost` itself is a plain file.
6. **Lake rejects `Aux` as a final module name component** for cross-platform portability.

### 3. Triggered and superseded items from ADR 0016

Three items in the table "Deferred, with their triggers" of [ADR 0016](adr-0016-model-and-surface.md)
are acted on here:

- **Curated public roots for the model (wait-for-breakage trigger superseded by owner decision of
  2026-12-07).** ADR 0016 deferred curating model roots until an internal-module refactor broke a
  caller or the verifier needed a model name outside the roots. Rather than waiting for breakage,
  the owner decision of 2026-12-07 supersedes that trigger alongside `34` ad-hoc `roots` in
  `lakefile.toml`, `181` leaf imports in `Model.lean`, and the observed manifest edit frequency
  (`21.9%` of the 196 most recent Lean commits on `c26a6d55` edited
  `packages/belay-sqlite-model/lakefile.toml`).
- **Examples out of the production library (wait-for-benchmark trigger superseded by owner decision
  of 2026-12-07).** ADR 0016 deferred extracting examples until a measured slowdown or size cost on
  the installed runtime, the gate, or the documentation inventory. The owner decision of 2026-12-07
  supersedes that benchmark trigger given the current `239` example modules (`8,376` code lines)
  built inside `belay-sqlite-model` and `10` example modules (`166` code lines) built inside
  `verifier-conformance`.
- **Lean's `module` system (`private` by default, `@[expose]`) (triggered).** Measured at
  `329`-module rebuilds on a single proof step, `54%`–`96%` internal file exposure across core model
  folders, `20` internal helper theorems in `Bags` alone excluded from public
  documentation-inventory ceremony in `E-MOD1`, and the `> 180` s pre-fix `PublicDocInventory` scan.

## Decision

### D1. `.lean` file limit of `350` `scc` code lines with consolidated namespaces

1. A `.lean` source file has **at most `350` non-comment, non-blank code lines** as counted by
   `scc 3.7.0` (`Code` field), with a target range of `150` to `300` code lines when a concept has
   enough material. Verso docstrings, plain-words proposition restatements, proof sketches, module
   walkthroughs, comments, and blank lines do not count against this limit.
2. Python (`.py`) and other non-Lean source files keep the existing `< 200` physical-line rule.
   `docs/development/review-checklist.md` (R12) and `AGENTS.md` are amended in Slice 1 to state
   both rules explicitly.
3. When files merge, each `namespace` block opens once per file (except where `section` scoping is
   required to isolate conflicting local `variable` or `instance` binders, as in `[BEq α]` versus
   `[DecidableEq α]`), and duplicate `variable`, `open`, and `set_option` lines are removed.
   Mechanical concatenation without namespace consolidation is forbidden.

### D2. Concept directories in a checked acyclic order, with declaration names unchanged

The 7-division, 28-team directory layout of 2026-11-10 and the `Shared/` division are retired. Each
package organizes its directories by its own domain concepts. A declaration's target concept
directory is determined by the semantic stratum of the types and operations it defines and
references, not by its 2026-11-10 team directory. Existing declaration names and Lean namespaces
(`Belay.Sqlite.Model`, `Belay.Sqlite.Model.Resolved`, `Belay.Sqlite.Model.Syntax`, and type-oriented
namespaces such as `Bags.Bag`, `Bags.Ranked`, `Database`, and `Query`) **stay fixed** so file
consolidation entails zero unmeasured renaming scope. A fast unit test
(`tests/test_concept_dag.py`, deadline `< 5` s) checks that directory-level imports form a strict
directed acyclic graph (DAG) with zero cycles.

#### 1. `packages/belay-sqlite-model/Belay/Sqlite/Model/` (10 core concept directories + `Codec/`)

Checked on `c26a6d55` across all `36,121` non-example kernel declarations (`13,746` non-internal
kernel declarations selected by `!internal` in `tools/theorem_dependency_exporter.lean`, which
includes generated recursors/projections such as `Affinity.rec` and excludes private declarations)
([verify_concept_dag.py](../../experiments/model-structure-audit/verify_concept_dag.py),
[concept_strata.py](../../experiments/model-structure-audit/concept_strata.py),
[partition_diagnostics.py](../../experiments/model-structure-audit/partition_diagnostics.py),
`raw/concept-dag-audit.json`). Because `partition_declarations` clamps each SCC to
`max(floor, min(ceiling, seed))`, `0` upward declaration edges holds by construction whenever the
`93` pinned domain anchors have no cross-concept cycle (`anchorShifts: []`). The fit diagnostics of
the partition with explicit seed rules for every folder (zero silent fallback) over those `13,746`
non-internal kernel declarations are:

- **Moves away from explicit folder seeds:** **`636` of `13,746` non-internal kernel declarations
  (`4.6%`)** — `233` lifted, `403` lowered (largest moves: `Mutation → Resolution` `281`,
  `Mutation → Execution` `160`, `Mutation → Query` `56`, `Query → Execution` `55`,
  `Execution → Query` `41`, `Query → Resolution` `22`).
- **Mixed-concept source files requiring manual splitting:** **`96` of `1,236` non-example source
  files with non-internal kernel declarations (`7.8%`)** — `95` spanning `2` concepts and `1`
  spanning `3` concepts.
- **Forced anchor paths vs. observed seed edges and design choices (`partitionSlack`):** **`8,876`
  of `13,746` non-internal kernel declarations (`64.6%`)** have kernel dependencies permitting a lower
  stratum than assigned (`2,061` of `2,130` in `Mutation`, `2,538` of `3,477` in `Resolution`,
  `1,571` of `1,856` in `Query`). Transitive kernel paths **between pinned domain anchors**
  demonstrate `Values < Syntax < Expressions < Resolution < Query < Mutation < Execution`,
  `Catalog < Resolution`, and `Bags < Query`. Additional concept edges observed **after seed
  assignment** (through non-anchor declarations or unanchored concepts) place `Bags < Certificates`,
  `Bags < Values`, `Values + Syntax < Catalog`, `Certificates < Query`, and `Execution < Codec`.
  Keeping `Query < Mutation` for most mutation definitions (even though `2,061` could sit lower) and
  keeping `Certificates` apart from `Bags` are explicit **domain-design choices** so query evaluation
  is settled before write semantics and certificate search stays decoupled from core bag operations.

Listed from base to top; each directory imports only itself, `Init` (plus
`Lean.Meta.Tactic.Simp.RegisterCommand` in `Resolution/TracedAttr`, `Resolution/StatementAttr`, and
`Execution/StepRuleAttr` under [ADR 0006](adr-0006-model-boundary-and-execution-levels.md)'s narrow
attribute-registration exception, and `Lean` in `Codec/`), and directories in its allowed lower
concepts. Estimated code lines share each file's `scc` code lines proportionally across its
non-internal kernel declarations (`raw/concept-dag-audit.json`):

| # | Directory | Est. code lines (min files ≤350) | Allowed model imports | Semantic stratum and contents |
| :-: | :--- | ---: | :--- | :--- |
| 1 | `Bags/` | 2,405 (≥7; ≥10 w/ roles) | none | `ND`, `Bag`, `Ranked`, choice and window enumerators, canonical forms, bag and ranked laws. |
| 2 | `Certificates/` | 214 (≥1) | `Bags` | Choice combinators, certificate checks (`Certainty`), certificate laws (`CertaintyLaws`), search proposals. |
| 3 | `Values/` | 4,107 (≥12) | `Bags` | `Value`, `Value.store`, `Row`, `Affinity`, `Collation`, `Identifier`, operator/function/counter/profile enums and reserved-name predicates (`Comparison`, `ArithmeticOperator`, `CompoundOperator`, `Resolved.ScalarFunction`, `Resolved.DateFunction`, `Resolved.JsonFunction`, `TimeKeyword`, `CounterKind`, `Profile`), `Counters`/`Counts` and pure counter-read data helpers, `Value.compare` and `Resolved.rowOrder`, scalar arithmetic/comparison/truth/printf/pattern/UTF-8, date-time, and JSON/JSONB value operations (excluding `Expr`-level evaluation and `Lean` codec instances). |
| 4 | `Syntax/` | 656 (≥2) | `Values` | Unresolved SQL AST (`Syntax.*`, tokens, `ConflictAlgorithm`, `Syntax.ForeignKeyAction`, SQL rewrite edits), the catalog-independent resolved policies, expression forms, and query forms (`Resolved.ConflictPolicy`, `Resolved.Expr`, `Resolved.Query`, `Resolved.PragmaRows`) referenced by `Catalog` constraints and generated columns, and `Resolved.Expr`-level structural traversal predicates (`Resolved.Expr.any`, `Resolved.Expr.readsClock`, `Resolved.Expr.readsClockHere`, `Resolved.Expr.readsCounterHere`; `Resolved.Statement`-level clock and counter predicates live in `Resolution/` and `Execution/`). |
| 5 | `Catalog/` | 371 (≥2) | `Values`, `Syntax` | `Catalog`, `CatalogTable`, indexes, views, `CatalogTrigger`, `CheckConstraint`, `GeneratedColumn`, `Database`, column affinities and defaults, and pure data-level row/NOT NULL/unique/primary-key constraint predicates on `Catalog` and `Database` (excluding query-evaluating pragmas, DDL transitions, and execution frame laws). |
| 6 | `Expressions/` | 410 (≥2) | `Catalog`, `Syntax`, `Values` | Single-row `Resolved.Expr` evaluation (`Resolved.Expr.evaluate`, `Resolved.Expr.eval`, `Resolved.Expr.mayFailOn`, `Resolved.Expr.mustFailOn`), `Resolved.Fault`, `Resolved.SubqueryRun`, `Resolved.EvalContext` (taking `Counters` from `Values` and a caller-supplied `subqueries` callback), three-valued `Truth`, scalar/date/JSON call evaluation, and expression-congruence laws (`raw/concept-dag-audit.json` shows `Expressions` currently references only `Values` and `Syntax`). |
| 7 | `Resolution/` | 10,216 (≥30) | `Expressions`, `Catalog`, `Syntax`, `Values` | `Resolved.Statement`, `ResolveContext`, `ResolveState`, `Scope`, `PrepareError`, constant-folding (`constantCellTraced`, `assignedExpression`), single-statement name/scope/CTE/view/trigger-body/DDL/DML/pragma resolvers (`resolveStatement`, `resolveInsert`, `resolveUpdate`, `resolveDelete`, `resolveBodySelect`, `resolveBodyStatement`, `resolveProgram`, `resolvePragma`, `resolveAddColumn`), `@[statement_arms]` dispatch equations of `StatementArms`, `TracedAttr`, and `StatementAttr`. |
| 8 | `Query/` | 15,160 (≥44) | `Resolution`, `Expressions`, `Catalog`, `Syntax`, `Values`, `Bags`, `Certificates` | `Resolved.Query.results`, `Resolved.Query.blockMeaning`, `Resolved.ExpressionRoot.answer`, query calm/quiet checks, aggregates and `sum` overflow, mutually recursive query-block, compound, window, and **subquery** evaluation and readiness (unifying `Queries/*` and `Schema/Dispatch`), read-only check pragmas (`Database.checkRows`, `Database.foreignKeyCheckRows`), and query-step finders under `Query/Finders/`. |
| 9 | `Mutation/` | 16,818 (≥49) | `Query`, `Resolution`, `Expressions`, `Catalog`, `Syntax`, `Values`, `Bags` | Write effects and foreign-key phases, `INSERT`, `UPSERT` (`LiteralData.upsertRun`), `INSERT … SELECT`, `UPDATE`, `DELETE`, `RETURNING`, `RowFrame`, foreign-key counters and actions, trigger execution (`runPrograms`), `CREATE`/`DROP`/`ALTER TABLE` (including `ADD COLUMN` backfill and generated-column writes), stored-SQL text rewrites, and their database-validity and key-uniqueness preservation laws. |
| 10 | `Execution/` | 17,435 (≥50) | `Mutation`, `Query`, `Resolution`, `Expressions`, `Catalog`, `Syntax`, `Values`, `Bags`, `Certificates` | `Connection`, `SqlState`, `Clock`, statement-level `Counters` transitions and execution laws, `Outcome`, `Output`, multi-statement script and schema-script resolution over `ResolveState` and `Catalog` (`resolveFrom`, `resolve`, `resolveSchema`, `resolveSchemaAndScript`), `Connection` step-output helpers (`resolvedStepOutput`), single-statement dispatch (`SqlState.statementRun`), multi-statement transitions (`advance`, `runSql`), `@[step_rule]` (`StepRuleAttr`), `Output.Permits` / `runScriptPermits` claims, two-state and frame laws, and conformance laws. |
| 11 | `Codec/` | 271 (≥1) | `Execution` and concepts below (plus `Lean`) | Separate Lake library target `Belay.Sqlite.Model.Codec` (not imported by `Belay.Sqlite.Model` or `Belay.Sqlite.Model.Exec`): `Lean.ToJson`/`FromJson`/`ToExpr` transport instances (`Codec`), `Json.Resolution`, and `ExecutionMessages`. |

**Internal sub-structure of the four large concepts (`59,629` of `68,063` proportionally allocated
lines, `87.6%`).** Rather than dumping 30–50 files flat into one directory, each of the four large
concepts organizes its implementation and `*Laws.lean` files under four named topic subdirectories
(sharing one `<Concept>.Exec` and `<Concept>` facade at the concept root):

- **`Resolution/` (`~10.2k` lines, `≥ 30` files):** `Scope/` (scopes, errors, restrictions, traced
  attributes), `Select/` (`FROM`/`JOIN`/aggregate/subquery/CTE resolution), `Write/` (`INSERT`/
  `UPDATE`/`DELETE`/`RETURNING`/trigger-body resolution), and `Ddl/` (`CREATE`/`DROP`/`ALTER`/
  `PRAGMA` resolution and `StatementArms`).
- **`Query/` (`~15.2k` lines, `≥ 44` files):** `Eval/` (query block, compound, window, aggregate,
  and recursive subquery evaluation), `Calm/` (calm/quiet/readiness checks, `integrity_check`,
  `foreign_key_check`), `Steps/` (bag-step soundness, completeness, and listing laws), and
  `Finders/` (certificate searchers exported only through `Belay.Sqlite.Model.Finders`).
- **`Mutation/` (`~16.8k` lines, `≥ 49` files):** `Writes/` (`INSERT`, `UPSERT`, `UPDATE`, `DELETE`,
  `RETURNING`), `ForeignKeys/` (FK phases, counters, and actions), `Triggers/` (trigger program
  execution and frame laws), and `Ddl/` (`CREATE`/`DROP`/`ALTER TABLE`, `ADD COLUMN`, generated
  columns, SQL text rewrites, validity and uniqueness preservation).
- **`Execution/` (`~17.4k` lines, `≥ 50` files):** `State/` (`Connection`, `SqlState`, `Clock`,
  `Outcome`, `Output`, script/schema resolvers), `Dispatch/` (`statementRun`, `advance`, `runSql`,
  `@[step_rule]`), `Frame/` (two-state, clock, counter, and read-frame laws), and `Claims/`
  (`Output.Permits`, `runScriptPermits`, conformance and counterexample laws).

#### 2. `packages/belay/Belay/Sqlite/` (6 user-surface concept directories)

Listed from base to top under `Belay/Sqlite/`:

1. `Syntax/` — SQL text translation (`Translation`), lexer/parameter/grammar helpers, static syntax
   declarations (`sql`, `sql_file`, `sql_module`, `db!`, Verso `sql` code-block syntax), and
   `SqlSourceRecord` source-span metadata (with no program execution or claim checking).
2. `Program/` — `Script`, `Sql` monad and `LawfulMonad`, `Env` (clock and counters), `Run`,
   `Database.run`, closed-database evaluation (`EvalDatabase`, `db!`), and statement-context editor
   name/table-origin metadata (`SqlNameInfo`, `SqlEditorInfo`, `SqlTableOrigins`).
3. `Claims/` — `Holds`, `Empty`, `Fails`, `Succeeds`, `returnsResult`/`returnsBag`/`returnsLists`/
   `returnsRows`/`returnsError`, `Sql.Equiv`, `Migration.PreservesAt` and `Migration.CommutesOn`,
   aggregate/SELECT claim rules, and statement-run / read-frame laws.
4. `Tactics/` — `sql_simp`, `sql_select`, `sql_listed`, `sql_run`, `sql_auto`, and phase rule
   attributes.
5. `Check/` — `#sql_check`, `sql_refute`, schema inference, compiled candidate screen, shrinker,
   counterexample formatting, SQLite shell replay, checked SQL commands (`sql!` with
   `(against := db)`, `sql_file`, `sql_module`), and executable Verso `sql` documentation-block
   checking (`SqlDocBlock`, `SqlDocCheck`, `SqlDocGuide`).
6. `ProofCost/` — standalone opt-in heartbeat collector, CLI argument parser (`ProofCostArguments`),
   and module-cost reader (`Belay.Sqlite.ProofCost`, not imported by `Belay`, depending only on
   `Syntax/` for `SqlSourceRecord`).

#### 3. `packages/verifier-conformance/`

After moving its `10` example files (`166` code lines: `7` `*Examples.lean` files plus the `3`
`#guard`-only `QueryOutputs.lean` example files) to `tests/model/Conformance/`, the remaining `20`
non-example files (`889` code lines) across 10 mirrored team folders collapse into
`VerifierConformance.lean` (added to `roots` already in Slice 2 so `tests/model/Conformance/` can
import `VerifierConformance` immediately), one flat directory `VerifierConformance/` (`Case`,
`Classify`, `Json`, `Native`, `Outputs`, `Predict`, `RunPass`, `RunPassLaws`, `Trace`, and related
helpers), and `ConformanceRunner.lean`.

### D3. Model and conformance example modules in a standalone Nix-cached Lake package

1. All `239` example modules (`8,376` `scc` code lines: `238` `*Examples.lean` files including the
   `2` shared database fixture files in `Queries/Fixtures/`, `65` code lines, and
   `Schema/Dispatch/Examples.lean`, plus `Values/Json/ExampleSupport.lean`, `19` code lines) in
   `packages/belay-sqlite-model` move to `tests/model/<Concept>/`. In
   `packages/verifier-conformance`, all `7` `*Examples.lean` files (`135` code lines) plus the `3`
   `#guard`-only `VerifierConformance/*/QueryOutputs.lean` example files (`31` code lines — where
   `VerifierConformance.Queries.Preparation.QueryOutputs` defines `Conformance.QueryOutputs.database`
   from `Resolved.QueryExamples.table` solely for the two `#guard` example files and has zero
   production importers) move to `tests/model/Conformance/` (`10` files / `166` code lines),
   transferring **`249` files / `8,542` `scc` code lines** in total.
2. **Built by Lake (`lean-package.nix`), not a custom Python compiler.** `tests/model/lakefile.toml`
   defines a test-only Lake package (`directory = "tests/model"` built via
   `build-support/lean-package.nix` in `build-support/default.nix` as `modelExamplesPackage`, with
   `requires = { "packages/belay-sqlite-model" = modelPackage; "packages/verifier-conformance" = verifierConformance; }`
   and `failOnWarnings = true`). Lake handles dependency ordering across inter-example imports,
   parallel compilation, and `.olean` replay natively (matching Mathlib's `MathlibTest`) without
   depending on `conformance`'s SQL translator or native C parser (R20). Edits to `tests/model/` do
   not rebuild `modelPackage` or rerun conformance corpus suites, and edits to `packages/belay` or
   `packages/belay-sqlite-text` do not rebuild `modelExamplesPackage`.
3. A fast source-only unit test (`tests/test_model_examples.py`, deadline `< 5` s) checks that
   `tests/model/lakefile.toml` builds every `.lean` file under `tests/model/` and enforces the
   import contract (R15): in Slice 2 the moved examples preserve imports of modules remaining in
   `modelPackage` (including `Belay.Sqlite.Model.Codec` modules) and `verifierConformance` while
   rewriting inter-example imports to their `tests/model/` module names; as per-concept PRs convert
   each concept to `module`, `tests/test_model_examples.py` tightens package imports to allow only
   the public entrypoints `Belay.Sqlite.Model`, `Belay.Sqlite.Model.Finders`,
   `Belay.Sqlite.Model.Codec`, and `VerifierConformance` (alongside sibling `tests/model/` modules).
4. Following `docs/development/lean-simplification-goal.md`, the `8,542` lines moved from `packages/`
   to `tests/model/` are recorded as a **transfer** (zero line-reduction credit). Only net lines
   deleted across `packages/ + tests/` count toward the 45,000-line goal.

### D4. External concept facades, direct internal `*Laws` imports, and a law-free `Model.Exec` root

1. **Two public facades per core concept, with direct `*Laws` imports allowed inside the model
   (owner decision 5, 2026-12-08).** Every core model concept `<C>` (`1` through `10` in D2.1)
   provides:
   - `Belay.Sqlite.Model.<C>.Exec` (`Defs`, `Choices`/`Eval` — operational types, decidable
     instances, and evaluators), and
   - `Belay.Sqlite.Model.<C>` (`public import` of `<C>.Exec` and `<C>.*Laws`).
   Import boundaries follow three rules:
   - **External packages (`packages/belay`, `packages/verifier-conformance`, `tests/`)** import
     only the four package roots (`Belay.Sqlite.Model`, `Belay.Sqlite.Model.Exec`,
     `Belay.Sqlite.Model.Finders`, `Belay.Sqlite.Model.Codec`), never leaf concept files.
   - **Executable modules inside `belay-sqlite-model` (`<HigherC>/Exec`, `Defs`, `Choices`,
     `Eval`)** import lower concepts **only through `<LowerC>.Exec`**, keeping `Model.Exec` free of
     `*Laws` modules.
   - **Law modules inside `belay-sqlite-model` (`<HigherC>/*Laws.lean`)** may import specific
     `<LowerC>/*Laws` (and `<LowerC>.Exec`) modules directly, subject to D2.1's allowed-concept DAG
     and an explicit prohibition in `tests/test_concept_dag.py` on importing another concept's
     `<LowerC>.Internal.*` modules directly (while Lean's `module` boundary blocks transitive
     visibility of `<LowerC>/Internal/*` through `<LowerC>` or `<LowerC>/*Laws`). Across all `854`
     theorem-declaring model modules on `c26a6d55` (`raw/concept-dag-audit.json`), an individual
     theorem-declaring module is referenced by a **median of `1` external model module (`max:
     47`)**, whereas current model modules with cross-concept references to `<C>`'s source-written
     theorems (including prerequisite theorems that will reside in `<C>.Exec`) number `0` (`Syntax`,
     `Execution`), `7` (`Certificates`), `8` (`Expressions`), `11` (`Catalog`), `27` (`Values`),
     `65` (`Bags`), `89` (`Resolution`), `92` (`Mutation`), and `101` (`Query`) across the 10 core
     concepts (and total cross-concept declaration referrers span `1` to `1,037`). Allowing direct
     internal `*Laws` imports (pruned with `lake shake`) avoids coupling higher-concept law files to
     unrelated `*Laws` siblings; exact rebuild differences will be measured on the converted layout.
2. **Classifier closure rule and sized law extraction.** `Belay.Sqlite.Model.Exec` `public import`s
   `<C>.Exec` for the 10 core concepts (excluding `Codec` and `Finders`), and
   `VerifierConformance.Classify` imports `Belay.Sqlite.Model.Exec`. In the compiled constant graph
   (`raw/concept-dag-audit.json` on `c26a6d55`), baseline `Classify`-closure model modules hold
   `266` source-written `theorem`s (`176` across `58` modules on the local `E-MOD1` tree `uwovltuu`),
   consisting of:
   - **`34` executable-referenced kernel prerequisite theorems** across the entire model (`27` in
     `Bags.*` and **`7` outside `Bags`**: `Certificates.eq_of_perm_of_allEqual`,
     `Certificates.cut_same`, `Output.beq_iff`, `Resolved.compareNormal_eq_iff`,
     `Resolved.compareNormal_lex`, `Resolved.compareRows_lex`, and `Syntax.Expr.same_iff`) that are
     transitively referenced in compiled kernel terms by non-theorem definitions or `Decidable`
     instances; and
   - **`232` standalone unreferenced theorems** (`95` in `Bags.*` and `Certificates.Certainty`
     already split in the local `E-MOD1` tree `uwovltuu`, plus **`137` standalone theorems across
     `53` `Classify`-closure modules** outside `Bags` and `Certificates.Certainty` —
     `Queries.Preparation`: `44`, `Queries.Evaluation`: `21`, `Queries.Select`: `13`, `Schema.Ddl`:
     `11`, `Shared.Execution`: `11`, and `37` across nine smaller teams). Those `53` modules divide
     into **`2` theorem-only modules (`4` theorems)**: `Programs.Scripts.SqlCounted` (`3`) and
     `Queries.Preparation.ConditionalCreation` (`1`), which declare zero non-theorem definitions or
     instances and drop out of `Classify`'s closure when their executable importers import the
     underlying definition modules directly; and **`51` mixed definition-and-theorem modules (`133`
     theorems)** that the per-concept PRs split into `*Laws.lean`.
   **Exact definition of the mechanical rule:** no `*Laws` module enters
   `VerifierConformance.Classify`'s import closure, and **every source-written kernel `theorem`**
   (every `ConstantInfo.thmInfo` corresponding to a source declaration — both public and `private`
   theorems, plus `Prop`-valued typeclass instances — identified from source declarations /
   `Lean.privateToUserName?` with source ranges rather than `!name.isInternalDetail` alone, because
   Lean's mangled `_private.*` names are flagged `internal: true` by the pinned exporter) declared
   in a `Belay.Sqlite.Model.*` module of `Classify`'s closure is transitively referenced in the
   compiled constant graph (`tools/theorem_dependency_exporter.lean`) by a non-theorem definition or
   `Type`-valued instance of `Belay.Sqlite.Model.Exec`.
   *Pilot gap in `E-MOD1` (local review pilot P2 on `uwovltuu`):* Under this exact definition
   (counting private theorems and `Prop` instances), `34` of `38` authored theorems in `E-MOD1`'s
   `Bags/{Defs,Choices,Eval}` pass and **`4` must move to `Bags/*Laws.lean`** when the `Bags` PR
   lands: `Bag.card_ofList`, `Bag.ofList_append`, `ND.ext` (used only by law files), and
   `ND.instLawfulMonad` (a `Prop` typeclass instance used only by law files, so moving it to
   `Bags/BagLaws.lean` keeps `Bags.Exec` free of unused `Prop` instances). Once all core concepts
   are converted, `EARLIER_LAW_MODULES` in `tests/model_run_imports_test.py` is deleted (empty) and
   the check covers the entire `Belay.Sqlite.Model` prefix.
3. **Four Lake roots and auto-synced sorted `globs` in `packages/belay-sqlite-model/lakefile.toml`.**
   - `globs` keeps explicit sorted module names so native link order stays independent of filesystem
     enumeration order, **but manual manifest editing stops in Slice 1**: `tools/sync_model_lakefile.py`
     generates the lexicographically sorted `globs` list from tracked package files, and
     `tests/test_model_package.py` verifies exact equality (`1,476` entries in Slice 1, shrinking as
     examples move and concepts consolidate).
   - Once all 11 model concepts are converted, the `34` ad-hoc `roots` of `Belay.Sqlite.Model`
     collapse to `Belay.Sqlite.Model` (`10` core concept facades), `Belay.Sqlite.Model.Exec` (`10`
     executable concept facades), and `Belay.Sqlite.Model.Finders`, plus the
     `Belay.Sqlite.Model.Codec` library target (which loses its two `*StatementExamples` roots in
     Slice 2 and collapses to single root `Belay.Sqlite.Model.Codec` in the `Codec` PR).

### D5. Bottom-up Lean `module` adoption with hidden bodies by default and `import all`

1. **Package scope (owner decision 6, 2026-12-08).** Every `.lean` file in
   `packages/belay-sqlite-model` and `packages/verifier-conformance` starts with `module`. Because
   plain files can import `module` files and `Belay.Sqlite.ProofCost` plus the surface command and
   tactic elaborators are plain metaprograms, `packages/belay`, `packages/belay-sqlite-text`, and
   `tests/` remain plain files in this ADR.
2. **Exposure and visibility rules inside `module` files (owner decision 8, 2026-12-08):**
   - **Hidden bodies by default with `import all` in same-concept `*Laws.lean` files.** Executable
     evaluator files (`Choices`, `Eval`, and `Codec` helpers) use plain `public section` (without
     `@[expose]`), keeping definition bodies out of exported `.olean` data so editing an evaluator
     body rebuilds only its defining file and its same-concept `import all` law files while
     replaying downstream `module`s (validated by local review pilot P4: `Bags/Choices` and
     `Bags/Eval` build across all 4 packages / `4,083` Lake jobs with `import all` in `Bags`'s `9`
     law/internal files and `3` `:= rfl` → `:= by rfl` adjustments).
   - **Narrow, documented `@[expose]` interface.** Only type-level definitions in `Defs` (inductives,
     structures, `Quotient`/`Monad` definitions unfolded in signatures) and an **explicitly
     documented list of cross-concept reduced definitions** per concept (each carrying a one-line
     reason, such as `decide +kernel`, `rfl`, `simp` unfolding, or Verso `{assert}` required by a
     higher concept) carry `@[expose]`. That documented list defines the real computational
     interface each concept exports. Local non-prerequisite helpers stay outside `public section`
     (module-private).
   - Public law files (`*Laws.lean`) use plain `public section` (without `@[expose]`) and private
     `import all` of their own concept's executable modules (never `public import all`), keeping all
     theorem proof terms in `.olean.private`.
   - Auxiliary multi-file proof machinery lives under `<Concept>/Internal/*.lean` (never named
     `Aux.lean`). `<Concept>/*Laws.lean` imports `<Concept>/Internal/*` with plain private `import`
     (never `public import`), and neither `<Concept>.lean` nor `<Concept>/Exec.lean` imports
     `Internal/*`.
3. **Tooling, compiler-enforced boundaries, and `lake shake`:**
   - `PublicDocInventory.lean` and `tools/public_doc_*.py` follow `isExported` import edges from
     each public entry root (`Belay.Sqlite.Model`, `Belay.Sqlite.Model.Finders`) and index constants
     by module index in a single pass; declarations in non-exported `Internal/*` modules and
     module-private declarations are excluded from public documentation requirements.
   - `ProofCost` reader (`ProofCostModuleData.lean`) loads `.olean`, `.olean.server`, and
     `.olean.private` when inspecting compiled `module` libraries.
   - `tests/test_model_ownership.py` parses `public`, `meta`, and `all` import modifiers and passes
     `-R <root>` to standalone `lean` invocations.
   - Once `module` conversion finishes across `belay-sqlite-model` and `verifier-conformance`,
     Lean's compiler itself rejects *transitive* cross-concept access to privately imported
     `<C>/Internal/*` declarations across `module` boundaries. Because an explicit
     `import Belay.Sqlite.Model.<C>.Internal.<Helper>` would still expose `<Helper>`'s `public`
     declarations to a direct importer, `tests/test_concept_dag.py` permanently enforces both the
     11-directory DAG and the ban on importing `<C>.Internal.*` from outside `<C>/` (or via
     `public import`), alongside the `Classify` executable closure (`tests/model_run_imports_test.py`),
     `Finder` isolation (`tests/model_finder_imports_test.py`), and plain-file package-root imports
     (`packages/belay`, `tests/model/`). `lake shake` (present in the pinned Lean 4.34.1 toolchain)
     runs at the end of each concept PR and Phase 4 to prune unused imports.

### D6. No shims, Nix type+value fingerprint preservation, and unreached-law audit

1. **No compatibility shims and synchronized anchors.** By R4, replaced micro-files and old division
   paths are deleted in the PR that replaces them; no re-export alias modules are left at old paths.
   Each PR updates `lakefile.toml` (via `tools/sync_model_lakefile.py`), `conformance/*_mutants.py`,
   `conformance/coverage_catalog.py`, and affected documentation paths in the same commit.
2. **Mechanical declaration type, proof-erased value, and axiom-set preservation via cacheable Nix
   derivations (R20).** In `E-MOD1` (`experiments/bags-module-pilot/raw/after/preservation.txt`),
   the pilot checked `ConstantInfo.type` across `276` authored `Bags` declarations; local review
   pilot P3 showed that extending the check to **definition values** takes `~7 s` for `281` `Bags`
   declarations (`0` kind diffs, `0` type diffs, and `1` of `72` value diffs in
   `Ranked.decidableForallArrange`, a tactic-proof term change eliminated by erasing proof subterms
   from values). Every restructure PR (Slice 2, each per-concept PR of Phase 3, and Phase 4) runs
   through two narrow, cacheable Nix derivations in `build-support/default.nix` (R20):
   - **Per-package fingerprint snapshot (`declarationFingerprints` in
     `build-support/declaration-fingerprints.nix`):** keyed narrowly on `leanToolchain`,
     `tools/export_declaration_fingerprints.lean`, the target compiled package derivation, and its
     transitive compiled import dependencies supplied explicitly on `LEAN_PATH` as in
     `build-support/theorem-dependencies.nix` (`[modelPackage]` for `Belay.Sqlite.Model*`;
     `[modelPackage, verifierConformance]` for `VerifierConformance`; and `[modelPackage,
     textPackage, plausiblePackage, surfacePackage]` for `Belay`, plus `modelExamplesPackage` in
     Slice 2). In a single pass over the compiled environment (loading `.olean`, `.olean.server`,
     and `.olean.private` across all modules in the package, including privately imported
     `<Concept>/Internal/*` modules), it writes one compact line for **every exported declaration**
     (all `ConstantInfo` kinds, including inductives such as `Resolved.JoinKind`, constructors,
     structures, recursors, definitions, instances, and theorems), every source-written
     non-exported declaration (definitions, instances, theorems, and inductives/structures,
     regardless of reachability), and every non-exported generated declaration belonging to a
     source-written declaration (such as constructors, projections, and recursors of a hidden
     inductive, so hiding an inductive's module preserves its generated declarations in the
     `"private"` inventory). A
     declaration is classified `visibility: "exported"` **if and only if** its defining module is in
     the package entry roots' `isExported` module closure **and** the declaration itself is public
     (so both a `public` declaration in a privately imported internal module such as
     `Bag.foldl_keepFirst` and a `private` declaration inside an exported module such as
     `Ranked.toBag_ofLists` are classified `"private"`). Each record stores the exact name,
     namespace-qualified user name (`Lean.privateToUserName?`), `visibility: "exported" | "private"`,
     `origin: "source" | "generated"` (determined by matching each declaration's range to the parsed
     source declaration and its declared name — or, for an anonymous `instance` command such as the
     anonymous `private instance` in `RowOrder.lean`, matching the `instance` command's source range
     to its elaborated instance declaration — rather than by range presence alone since Lean 4.34.1
     assigns ranges to generated declarations such as derived instances, so invariants (2) and (3)
     unambiguously select source-written declarations), `ConstantInfo` kind, normalized
     `ConstantInfo.type` hash, **proof-erased `ConstantInfo.value` hash** (for non-theorem
     definitions and instances), ordered constructor user names (`Lean.privateToUserName?`) and
     normalized constructor types using namespace-qualified user names for private type references
     (for inductives and structures, so moving a `private structure` across modules preserves its
     constructor hash while removing or altering a constructor fails immediately), and sorted
     `Lean.collectAxioms` set. Normalization erases binder
     macro scopes, replaces compiler-generated helper references (`match_*`, `_proof_*`) with their
     proof-erased content hashes, encodes every computational reference to a source-written helper
     (public or private alike, identically on both sides of the comparison) as the pair
     `(userName, resolvedCalleeContentHash)` computed bottom-up over the definition SCC DAG (so
     hiding a helper into `newlyHidden` leaves unchanged callers' hashes identical, while changing a
     private helper's proof-erased content or redirecting a caller to a different same-named private
     helper with a different proof-erased fingerprint changes the caller's hash immediately), and
     **erases `Prop`-typed proof subterms from definition values** before hashing so tactic-proof
     churn inside `Decidable` instances does not cause false positives.
   - **Inventory and visibility diff (`declarationPreservation` in `tests`):** keyed narrowly on the
     post-PR `declarationFingerprints` (including `modelExamplesPackage` in Slice 2), the PR's
     **immutable** committed pre-PR baseline fingerprint file (`plans/<pr>-pre-fingerprints.jsonl`,
     generated from that PR's **actual parent revision** at branch creation or rebase and never
     overwritten at PR completion), an explicit per-PR visibility-change manifest
     (`plans/<pr>-visibility-changes.json` with `{ "newlyHidden": [...], "movedToExamples": [...],
     "newlyAdded": [...] }`), and `tools/check_declaration_preservation.py`. The checker enforces
     four invariants via a **distinct one-to-one post-PR match** (no two pre-PR declarations may
     collapse onto the same post-PR declaration, including when a previously exported helper becomes
     private): (1) every pre-PR exported declaration must either appear in `newlyHidden`, leave the
     public export set, and match a distinct surviving post-PR `"private"` declaration in the same
     production package (retaining its exact name or namespace-qualified user name, kind, type hash,
     proof-erased value hash, and axiom set); or (in Slice 2 only, covering moved example roots such
     as `Codec.StatementExamples.decoded`) appear in `movedToExamples`, leave its production
     package, and match a distinct surviving declaration in `modelExamplesPackage` retaining its
     exact namespace-qualified user name, kind, type hash, proof-erased value hash, and axiom set;
     or remain exported in its production package retaining its exact name, kind, type hash,
     proof-erased value hash, and axiom set; (2) every pre-PR source-written `"private"`
     non-theorem declaration — computational helpers (such as `Compound.admits`), instances, and
     inductives/structures — must match a distinct post-PR declaration (not already claimed by
     invariant (1)) in the same production package (or in `modelExamplesPackage` only when listed
     in `movedToExamples` for Slice 2) retaining its exact namespace-qualified user name, kind,
     type hash, proof-erased value hash (when present), constructor signature hash (for inductives
     and structures), and axiom set; (3) every pre-PR
     source-written
     `"private"` theorem (such as `Ranked.toBag_ofLists`) must have a distinct one-to-one post-PR
     match in the same production package (or in `modelExamplesPackage` only when listed in
     `movedToExamples` for Slice 2) retaining its exact namespace-qualified user name, kind,
     normalized type hash, and `Lean.collectAxioms` set, upholding D2's fixed-name rule and D6.3's
     zero-law-deletion guarantee for both public and private theorems; and (4) every newly exported
     public declaration must appear in `newlyAdded`.
3. **Unreached-law audit check and pure restructure PRs (owner decision 9, 2026-12-08).** Local
   review pilot P5 on the `E-MOD1` tree `uwovltuu` measured **`601` authored non-example model
   theorems (`7,186` code lines, `16.8%` of `42,668` theorem lines)** unreached from downstream
   packages, model examples, Lean test files, documentation references, and attributes (largest
   groups: `Queries.Steps` `115` / `2,165` lines, `Schema.Rows` `72` / `1,015`, `Queries.Evaluation`
   `121` / `755`, `Schema.Ddl` `50` / `577`, `Programs.Scripts` `47` / `561`). Slice 1 adds a
   cacheable Nix audit target (`unreachedModelLaws`, reusing `theoremDependencies`) that lists every
   such unreached model theorem by concept. **Concept restructure PRs remain pure moves (`0` law
   deletions)** so D6.2 fingerprints stay 1:1 verifiable; deleting unreached non-capability laws (or
   retaining them with an explicit named reason such as `"part of the public law set of operator X"`,
   governed by the capability baseline in `docs/development/lean-simplification-goal.md`) happens in
   separate follow-up PRs per concept.

## Order, sizing, and freeze policy

Non-example `belay-sqlite-model` holds `68,155` non-root code lines (`68,336` with
`Belay/Sqlite/Model.lean`; `~28×` `Bags`'s `2,441` lines), includes `96` mixed-concept files
requiring manual splits, and removes `137` standalone theorems from `Classify`'s closure (`2`
theorem-only modules / `4` theorems plus `51` mixed modules / `133` theorems). By owner decisions 7
and 10 (2026-12-08):

- **Slices 1 and 2 require no model freeze** and may land independently while active ADR 0035
  follow-ups continue.
- **Phase 3 (one bottom-up PR per concept) requires a hard model-branch freeze** (no concurrent
  `belay-sqlite-model` feature branches) and waits until **ADR 0035 Slice 4 (`#533`), issue `#531`,
  and ADR 0035 Slice 5** have merged or been explicitly deferred by the owner.

Work lands in four phases, each PR with its own task and status files in `plans/` and passing all
Nix suites, the D6.2 type+value fingerprint preservation check, and frozen corpus verdicts:

1. **Slice 1 — Guardrails, line-limit rule, auto-synced `lakefile.toml`, Nix fingerprint &
   unreached-law derivations, and `module`-ready tooling (no freeze).**
   Amend `review-checklist.md` R12 and `AGENTS.md` (D1); add `tools/sync_model_lakefile.py` and the
   sorted-`globs` equality check in `tests/test_model_package.py` (D4.3); add
   `tools/export_declaration_fingerprints.lean`, `tools/check_declaration_preservation.py`, and the
   cacheable `declarationFingerprints`, `declarationPreservation`, and `unreachedModelLaws` Nix
   derivations in `build-support/` (D6.2, D6.3, R20; each subsequent restructure PR commits its own
   immutable `plans/<pr>-pre-fingerprints.jsonl` derived from that PR's actual parent revision);
   land the generic `module`-ready reader and parser updates from `E-MOD1`
   (`PublicDocInventory`, `ProofCostModuleData`, `test_model_ownership.py`,
   `model_finder_imports_test.py`, and generic `module`/`isExported` parsing in
   `model_run_imports_test.py` and `test_model_package.py`); add `tests/test_concept_dag.py`
   ratcheting current directory edges and banning cross-concept `Internal.*` imports.
2. **Slice 2 — Extract `249` model and conformance example modules to `tests/model/` (D3, no
   freeze).**
   Move all `239` model example modules (`8,376` code lines, including `Queries/Fixtures/*` and
   `Values/Json/ExampleSupport.lean`) and `10` conformance example modules (`166` code lines: `7`
   `*Examples.lean` plus `3` `#guard`-only `VerifierConformance/*/QueryOutputs.lean`) into
   `tests/model/`; add `VerifierConformance.lean` to `packages/verifier-conformance/lakefile.toml`
   `roots`; add `tests/model/lakefile.toml`, the `modelExamplesPackage` Lake derivation in
   `build-support/default.nix` (over `leanToolchain`, `modelPackage`, and `verifierConformance`),
   and `tests/test_model_examples.py` in `tests/nix_suites.json`. Record the exact transferred `scc`
   line count (`8,542`) in `docs/development/lean-simplification-goal.md`.
3. **Phase 3 — One bottom-up PR per concept across `belay-sqlite-model` and `verifier-conformance`
   (owner decision 10, under model freeze).**
   Land 12 small, independently revertible PRs in topological order — `Bags` (moving the 4
   unreferenced theorems identified by P2 to `Bags/*Laws.lean` and hiding `Choices`/`Eval` bodies
   with `import all`), `Certificates`, `Values`, `Syntax`, `Catalog`, `Expressions`, `Resolution`
   (with `Scope/`, `Select/`, `Write/`, `Ddl/` subdirectories and dropping
   `Queries.Preparation.ConditionalCreation` from executable imports), `Query` (with `Eval/`,
   `Calm/`, `Steps/`, `Finders/` subdirectories), `Mutation` (with `Writes/`, `ForeignKeys/`,
   `Triggers/`, `Ddl/`), `Execution` (with `State/`, `Dispatch/`, `Frame/`, `Claims/` and dropping
   `Programs.Scripts.SqlCounted`), `Codec`, and `VerifierConformance` (flat `VerifierConformance/`
   plus `VerifierConformance.lean` and `ConformanceRunner.lean`). Each PR converts its concept to
   `module` (hidden bodies + `import all` + documented `@[expose]` list), splits mixed-concept and
   mixed-`Classify`-closure files, merges split clones and namespace blocks (`≤ 350` code lines),
   prunes unused imports with `lake shake`, and passes D6.2's 1:1 type+value fingerprint check
   (`0` law deletions; unreached non-capability laws are pruned in separate follow-up PRs per D6.3).
   The final PR (`VerifierConformance`) collapses `packages/belay-sqlite-model/lakefile.toml`
   `roots` to the four roots of D4.3, deletes `EARLIER_LAW_MODULES` in
   `tests/model_run_imports_test.py` in favor of D4.2's compiled reachability check, tightens
   `tests/test_model_examples.py` to the four public entrypoints, and flips `tests/test_concept_dag.py`
   to require **0** directory cycles for `belay-sqlite-model` and `verifier-conformance`.
4. **Phase 4 — Reorganize `packages/belay` into its 6 user-DSL concepts (D2.2).**
   Consolidate the `347` surface module and tool files (keeping `packages/belay/lakefile.lean` at
   the package root) into `Syntax`, `Program`, `Claims`, `Tactics`, `Check`, and `ProofCost`
   (`≤ 350` code lines, merged namespaces, unchanged declaration names, plain files importing
   `Belay.Sqlite.Model` and `Belay.Sqlite.Model.Codec`), run `lake shake`, verify D6.2 type+value
   fingerprints, align `tests/surface/` imports, and flip `tests/test_concept_dag.py` to require
   **0** directory cycles across `packages/belay`.

*Note on transient rebuilds during Phase 3:* While lower concepts are `module` files and upper
concepts are still plain files, editing a proof or hidden body in a converted concept rebuilds plain
importers above it (as measured in `E-MOD1`). Completing Phase 3 establishes the full `module` graph
across `belay-sqlite-model` and `verifier-conformance`.

## Consequences

- **Comprehension and navigation.** `packages/` drops from `1,896` micro-files across mirrored
  org-chart trees to roughly `350`–`400` cohesive files across 10 core SQLite model concepts (with
  explicit 4-topic sub-structure inside the four large concepts, plus `Codec/`) and 6 surface DSL
  concepts, with 0 duplicate split-clone filenames, unchanged declaration names, and auto-generated
  `lakefile.toml` `globs` starting in Slice 1.
- **Expected line effect (no progress claimed beyond it).** At `E-MOD1`'s measured `5.5%–5.7%`
  boilerplate reduction (`46.8%` of structural lines), this restructure is expected to delete
  approximately **`~3,900` code lines in `belay-sqlite-model`** and **`~5,100` to `5,500` `scc`
  code lines across all `packages/`** (`~6.7%` to `7.2%` of the `76,326`-line gap between `121,326`
  maintained Lean lines on `c26a6d55` and `45,000`), recorded separately from the `8,542` lines
  transferred with zero credit to `tests/model/`. Because `68,336` model lines comprise `14,048`
  statement lines (`20.6%`), `28,892` proof lines (`42.3%`), and `25,396` other code lines
  (`37.2%`), this ADR makes no claim of progress toward `45,000` beyond its `~5,100`–`5,500`-line
  structural boilerplate deletion; further reductions require separate unreached-law pruning (D6.3
  follow-up PRs, up to `7,186` lines in local pilot P5) and semantic/law simplification ("Not
  decided here").
- **Capability effects.** This ADR plans no capability losses relative to its pre-PR baseline
  (`S01–S17`, `M01–M13`). D6.2's proof-erased value-hash check catches silent evaluator-body changes
  mechanically in addition to type and axiom preservation; each milestone recorded in
  `docs/development/lean-simplification-goal.md` still assesses affected capability groups under the
  goal's full retention rules (native conformance, kernel proofs, checked documentation, and client
  applications), **marking any group whose full retention audit is not re-run at that milestone as
  `unknown`** per the goal's scoring rules.
- **Scoped incremental proof-body and hidden-body replay.** Once Phase 3 completes `module`
  conversion across `belay-sqlite-model` and `verifier-conformance`, editing a theorem *proof body*
  or a **hidden (non-`@[expose]`) definition body** inside the model is projected (from `E-MOD1`'s
  14 `Bags` `module`s and local review pilot P4's 5-file probe) to rebuild only its defining module
  (plus same-concept `import all` law files for hidden-body edits) and replay downstream model and
  conformance `.olean`s, subject to three explicit bounds:
  1. **Model and conformance builds only:** `packages/belay` (`347` files) and `tests/` remain plain
     files, so `just dev-build` (which builds the model, text, conformance, and surface packages)
     still rebuilds plain `packages/belay` importers after a model edit, and test or
     `modelExamplesPackage` checks still rebuild plain `tests/` importers until surface `module`
     adoption is decided.
  2. **Proof bodies and hidden bodies only:** adding a new public theorem, changing a theorem
     signature, or editing an explicitly `@[expose]` definition updates exported `.olean` data and
     recompiles importers of that module (narrowed across concepts by D4.1's direct `*Laws` imports
     rather than coarse concept facades).
  3. **Projected, not yet measured full-model:** replay counts extrapolate from `Bags` (`14`
     `module`s) and the 5-file P4 probe and will be measured end-to-end once Phase 3 completes.
- **Decoupled classifier and mutant builds (no clean-build speedup).** Clean `Classify` build CPU
  time did not materially change in `E-MOD1` (`312.1 s → 307.1 s`), `.olean.private` loading in a
  `module`-converted conformance package was not measured, and `Bags`'s `88%` public `.olean` byte
  reduction (`5.16 MB → 0.64 MB`) reflects the repository's most law-heavy leaf concept rather than
  a uniform model-wide ratio. The concrete gain of `Belay.Sqlite.Model.Exec` is **decoupling
  `VerifierConformance.Classify` and mutant builds from `*Laws.lean` edits**.
- **Execution cost, freeze window, and one-time cache/anchor churn.** Consolidating `68,155`
  non-root non-example model lines (`68,336` with `Belay/Sqlite/Model.lean`), splitting `96`
  mixed-concept files and `51` mixed `Classify`-closure files, and rerouting `2` theorem-only
  `Classify`-closure modules requires a hard model-branch freeze during Phase 3, updates file paths
  in `conformance/*_mutants.py`, and invalidates pre-move Lake caches once per concept PR.

## Alternatives considered

**Keep `< 200` physical lines, or cap at `220` `scc` code lines.** Rejected: `< 200` physical lines
penalizes Verso docstrings and created 1,896 ~40-line micro-files. `E-MOD1` tested `220` `scc` code
lines and showed that 7 of 12 files hit `216`–`220` lines across 7 separate law files; `350` lets
cohesion set file boundaries while keeping files under ~500 physical lines.

**Use blanket `@[expose] public section` on all executable `Choices`/`Eval` files.** Rejected after
the second external review (owner decision 8, 2026-12-08): local review pilot P4 proved that blanket
`@[expose]` rebuilds every importer on any body edit, whereas hiding bodies by default with
`import all` in same-concept `*Laws.lean` files builds `Bags` across all 4 packages (`4,083` jobs)
and replays downstream `module`s on body edits.

**Delete unreached laws inline during concept restructure PRs.** Rejected after the second external
review (owner decision 9, 2026-12-08): mixing law deletion into file-consolidation PRs weakens
1:1 D6.2 fingerprint review. Adding the unreached-law audit check in Slice 1 and pruning unreached
non-capability laws in separate follow-up PRs keeps restructure PRs mechanically auditable.

**Group concepts 1–11 into two large multi-concept slices (Slices 3–4).** Rejected after the second
external review (owner decision 10, 2026-12-08): with D6.2's type+value fingerprints, landing one
bottom-up PR per concept makes every PR smaller to review, verify, and revert.

**Force internal cross-concept `*Laws.lean` files to import coarse `<Concept>` facades.** Rejected
after external review (owner decision 5, 2026-12-08): `raw/concept-dag-audit.json` shows that an
individual theorem-declaring module today is referenced by a median of `1` external model module
(`max: 47` across `854` theorem-declaring modules), whereas the current model modules referencing
any source-written theorem of `<C>` (including prerequisite theorems in `<C>.Exec`) number `65`
(`Bags`), `89` (`Resolution`), `92` (`Mutation`), and `101` (`Query`) (`0` to `101` across all 10
core concepts, and `1` to `1,037` total cross-concept declaration referrers). Keeping `<Concept>`
and `<Concept>.Exec` for external packages and `Exec` strata while letting `*Laws.lean` import
specific lower `*Laws` modules (minimized with `lake shake`) avoids coupling higher-concept law
files to unrelated siblings without claiming an unmeasured rebuild count before Phase 3 completes.

**Compile `tests/model/` with a custom Python topological compiler.** Rejected after external review
(2026-12-08): a standalone Lake package (`tests/model/lakefile.toml` built by
`build-support/lean-package.nix`, like Mathlib's `MathlibTest`) provides dependency ordering,
parallel compilation, and `.olean` caching with no custom build driver.

**Realign Lean declaration namespaces to `Belay.Sqlite.Model.<Concept>`.** Rejected after external
review (2026-12-08): renaming thousands of declarations adds unmeasured churn with no cited present
problem and departs from Lean's convention of placing theorems in the namespace of their principal
type.

**Adopt `module` only in selected leaf concepts.** Rejected by `E-MOD1` evidence: plain importers
see through `module` boundaries and force Lake to rebuild across facades (`329 → 356` modules). Full
bottom-up `module` adoption across `belay-sqlite-model` and `verifier-conformance` is required for
model-internal encapsulation and proof-body / hidden-body replay.

**Convert `packages/belay` and `packages/belay-sqlite-text` to `module` in this ADR.** Deferred
(owner decision 6, 2026-12-08): `Belay.Sqlite.ProofCost` and the surface command/tactic elaborators
use plain metaprogramming and `@[extern]` C parser linkage. Separating surface `module` + `meta`
adoption into a dedicated follow-up pilot avoids compounding elaborator risk with a 1,900-file
reorganization, at the stated cost that `just dev-build` continues rebuilding plain surface
importers after model edits until then.

**Merge files mechanically by script without merging namespace and `variable` blocks.** Rejected by
`E-MOD1` Run 1 evidence: against the transfer-adjusted `2,517`-line baseline (`2,441 + 76` moved
in), mechanical concatenation increased `Bags` by `+69` code lines (`+2.7%`, to `2,586` lines),
whereas namespace consolidation in Run 2 deleted `139` code lines (`−5.5%`, to `2,378` lines).

## Not decided here

- **Law and proof simplification to reach the 45,000-line goal.** Because `68,336` model code lines
  comprise `14,048` theorem-statement lines (`20.6%`), `28,892` proof lines (`42.3%`, with `42.6%`
  of proof lines concentrated in the `312` longest proofs), and `25,396` other code lines (`37.2%`),
  proof-tactic changes can only shrink the `28,892` proof lines, whereas reducing the `39,444`
  statement + definition lines requires fewer laws (via D6.3's follow-up pruning PRs) and more
  general laws. Candidate workstreams for dedicated pilots and ADRs under
  `docs/development/lean-simplification-goal.md`:
  1. Generic or derived per-statement laws and `grind` automation targeting the `312` longest proofs
     and hand-written `@[statement_arms]` / `StatementRunLaws.*` equations (`Std.Do` / `mvcgen` is
     already used for surface program composition in `Belay/Sqlite/Programs/Reasoning/` and is not
     proposed for feature-specific per-statement model laws).
  2. A single generic AST traversal / recursion scheme with its laws proved once, replacing parallel
     structural recursions over `Resolved.Expr` and `Resolved.Statement` (expression predicates,
     clock reads, and counter reads).
  3. Auditing `Bags` (`1,449` law lines) against Lean's `Init` `List.Perm` library and ℕ-valued
     relation / provenance-semiring formulations (Green et al. 2007), alongside structural
     comparisons with prior mechanized and engine-tested SQL semantics (Guagliardo & Libkin 2017;
     Benzaken & Contejean 2019; Ricciotti & Cheney 2022; HoTTSQL).
- Converting `packages/belay` (using `meta` sections/imports for `ProofCost` and surface
  elaborators) and `packages/belay-sqlite-text` to Lean's `module` system so `just dev-build` avoids
  surface rebuilds on model proof-body or hidden-body edits.
- Fixes to the pre-existing `ParserLibrary.lean` `sql` token failure when running
  `PublicDocInventory` over the full `Belay` surface root (`E-MOD1` `REPORT.md` §2).
- A multi-engine `Belay` surface interface (remains governed by ADR 0016's second-engine trigger).

## Owner decisions

1. **Line-limit metric (D1, 2026-12-07):** Replace `< 200` physical lines for `.lean` files with an
   `scc` code-line cap (refined from `220` to `350` after `E-MOD1` measured 7 of 12 files hitting
   `216`–`220`).
2. **Concept directories replacing divisions and teams (D2, 2026-12-07):** Retire the 7-division /
   28-team layout and `Shared/` in favor of domain-concept directories.
3. **Examples moved to `tests/model/` (D3, 2026-12-07):** Move example modules out of the production
   libraries into `tests/model/`.
4. **Pilot-gated `module` adoption (D4, D5, 2026-12-07):** Run pilot `E-MOD1` on `Bags/` first and
   incorporate its findings into ADR 0036 before commencing repository refactoring.
5. **Cross-concept law imports inside the model (D4.1, 2026-12-08):** Keep `<Concept>` and
   `<Concept>.Exec` facades for external packages and `Exec` strata, while allowing model
   `*Laws.lean` files to import specific lower-concept `*Laws.lean` files directly (minimized with
   `lake shake` and checked by the 11-directory DAG test).
6. **Surface `module` scope and rebuild claim (D5.1, Consequences, 2026-12-08):** Keep
   `packages/belay` and `packages/belay-sqlite-text` as plain files in ADR 0036 and explicitly scope
   replay to model and conformance builds, deferring surface `module` + `meta` conversion.
7. **Slice gating and model freeze (Order, 2026-12-08):** Allow Slices 1 and 2 to land before a
   model freeze, and gate Phase 3 on a model-branch freeze after ADR 0035 Slice 4 (`#533`), issue
   `#531`, and ADR 0035 Slice 5.
8. **Hidden bodies by default with `import all` (D5.2, 2026-12-08):** Default executable evaluator
   files (`Choices`, `Eval`) to hidden bodies (`public section`, no `@[expose]`) with `import all`
   in same-concept `*Laws.lean` files, exposing only type-level `Defs` and a documented list of
   cross-concept reduced definitions.
9. **Unreached-law audit check and pure restructure PRs (D6.3, 2026-12-08):** Add the cacheable
   unreached-law audit check in Slice 1, keep concept restructure PRs pure fingerprint-verified
   moves (`0` deletions), and delete or justify unreached non-capability laws in separate follow-up
   PRs per concept.
10. **One bottom-up PR per concept (Order, 2026-12-08):** Split model and conformance conversion
    into one bottom-up PR per concept (mechanically verified by D6.2 type+value fingerprints),
    still gated on the post-ADR-0035 freeze.
