# ADR 0036: Concept modules and Lean module boundaries

Date: 2026-12-07; amended 2026-12-08, 2026-12-09 after three external reviews, 2026-12-10 (owner decision 15), 2026-12-17 (owner decision 16), and 2026-12-19 (Phase 4 import checks and decision 16).
Status: ACCEPTED by the owner on 2026-12-07 (amendments accepted on 2026-12-08, 2026-12-09, 2026-12-10, 2026-12-17, and 2026-12-19).
Proposed amendment, 2026-12-23. D4.2 and D6.3 below include compiler
substitutions. The amendment takes effect on owner approval and merge.

Amendment accepted 2026-12-26. [ADR 0037](adr-0037-nondeterministic-execution.md)
adds D2.4 and extends D4 and D5 to the shared Lean package.

Owner update, 2026-12-19. The declaration comparisons in D6.2 applied to the
reorganization through Phase 4. The owner retired those checks after the last move.
The [Phase 4 revision](https://github.com/vihren-dev/belay/tree/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf)
retains the exporter, manifests and Nix targets described below. The concept
graph, executable boundaries and D6.3 unreached-law audit remain in force.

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
- The external-review pilot scripts, 5-file `import all` probe, patches, and raw outputs (P1–P8 on
  `c26a6d55` and the local `E-MOD1` tree `uwovltuu`), archived in
  [experiments/adr36-review-pilots/README.md](../../experiments/adr36-review-pilots/README.md) with
  raw outputs under `experiments/adr36-review-pilots/raw/`.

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
`266` inside). By declaration role on `c26a6d55` (archived review pilot P6), those `68,336` model code
lines divide into **`14,048` theorem-statement lines (`20.6%`)**, **`28,892` proof lines
(`42.3%`)**, and **`25,396` other code lines (`37.2%`)** (`312` longest proofs = `12,299` proof
lines, `42.6%` of all proof lines; median proof `5` lines; `1,238` proofs `≤ 3` lines).

The pilot projected a net reduction of about 3,900 code lines in the model and
5,100–5,500 across packages. Through Phase 4, maintained Lean instead grew by
2,049 lines from the start of the stack at `6cc78de7` (see [Consequences](#consequences)).
The primary goals are **structural comprehension, acyclicity,
incremental build isolation, and machine-verified module boundaries**.

This ADR replaces the division-and-team directories with domain-concept directories (with
navigation subdirectories inside the four large concepts, stratum #4 named `Forms/`, and existing
declaration names fixed), raises the `.lean` file limit to `350` `scc` code lines with merged
namespace blocks, moves the 249 example modules into a standalone Lake package under `tests/model/`
cached by Nix, gives core model concepts `<Concept>` and `<Concept>.Exec` facades (with `<Concept>.Exec`
optional for small concepts `< 1,000` lines / `≤ 3` files) while allowing direct cross-concept
`*Laws` imports inside the model, auto-syncs `lakefile.toml` `globs` in Slice 1, adopts Lean
4.34.1's `module` system bottom-up across `belay-sqlite-model` and `verifier-conformance` with
**hidden bodies by default, `import all` in same-concept `*Laws` files, and API lemmas preferred
over `@[expose]`**, separates Phase 3 into mechanical relocation/`module` conversion (Phase 3a, `8`
PRs) followed by intra-concept file and namespace merging (Phase 3b, per concept) under exclusive
repository focus until all ADR 0036 stages merge, gates restructure PRs on a fixed-size SHA-256
digest of **type + proof-erased value fingerprints**, and adds a Slice 1 compiled-root audit check
for unreached laws to feed separate follow-up deletion PRs.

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
| Role breakdown of `68,336` model code lines (archived review pilot P6): statements / proofs / other | 14,048 (`20.6%`) / 28,892 (`42.3%`) / 25,396 (`37.2%`) |
| `Classify` closure model files / code lines (`266` baseline theorems; local `E-MOD1` tree `uwovltuu` measured `399 / 18,304`, `−16` net `Bags` modules) | 415 / 19,293 |
| Non-example model files / code lines outside `Classify` closure (laws + non-`Classify` executable code such as `Finders`) | 828 / 48,862 |
| Compiled source-written `theorem` declarations across the `1,243` non-example model files (`2,845` outside + `266` inside `Classify` closure) | 3,111 |
| Unreached non-example theorems (pilot P5 on `uwovltuu`): compiled packages + examples only / after also adding attributes + test & doc text mentions | 1,541 theorems / 601 theorems (`7,186` lines, `16.8%` of theorem lines) |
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

At the Resolution stage of Phase 3a, the model imports Lean outside the structural
closure of `tests/test_model_ownership.py` for the following purposes.

- `Frontend/Codecs/Codec.lean` and `Values/Json/Resolution.lean` support the codec.
- [ADR 0006](adr-0006-model-boundary-and-execution-levels.md) lists the attribute
  registrations and the Resolution proofs that need
  `Lean.Meta.Tactic.Simp.RegisterCommand` at compile time.

### 2. Findings from the `E-MOD1` pilot (`uwovltuu` on `d046996a`) and archived review pilots (P2–P4, P7–P8)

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

Six technical rules emerged from `E-MOD1` and the archived review pilots (P2–P4, P7–P8):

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
3. **Plain importers defeat `module` boundaries.** A plain (non-`module`) Lean file can reference `public` declarations of a
   privately imported internal module, can unfold non-exposed `public def` bodies, and is rebuilt by
   Lake after every proof edit below it. Between `module` files inside `Bags`, editing a theorem
   *proof body* rebuilt `1` module and replayed `13`. In archived pilot P4's five-file Lean `v4.34.1` probe
   (`experiments/adr36-review-pilots/probe-import-all/`), editing a hidden `public def` rebuilt
   its defining module and the law file using `import all`. Lake reused downstream modules
   in that probe. With blanket `@[expose]`, the edit rebuilt every importer in the probe.
   The full Phase 3a graph did not reproduce the hidden-body isolation.
   Since a `module` file cannot import a plain file, adoption must proceed bottom-up.
4. **Type definitions in `Defs` need `@[expose]`; `Choices`/`Eval` can hide bodies via `import
   all`.** Without `@[expose]`, `Bags/Defs.lean` fails compilation on the `Monad` instance of `ND`
   and `Quotient` operations whose types are unfolded in downstream signatures. However, archived
   review pilot P4 on the `E-MOD1` tree showed that `Bags/Choices` and `Bags/Eval` build **without
   `@[expose]`** when `Bags`'s `9` law and internal files use `import all` and `3` theorems switch
   from `:= rfl` to `:= by rfl` (a bare term `rfl` needs exposed bodies), with all four packages
   building (`4,083` Lake jobs). Follow-up pilot P7 converted `Certificates` (`4` files + facade) to
   `module` over those hidden `Bags` bodies — the first measured boundary between two `module`
   concepts — and built all four packages (`4,083` jobs) with only **`1` exposed definition** in
   `Bags/Eval` (`Ranked.windowLists`, unfolded by `simp` in a `Certificates` law that can instead
   rewrite with a public `windowLists` lemma, as `windowLists_cons` already exists in
   `Bags/Internal`). Across the whole baseline model, pilot P8 found at least `37` lower-concept
   definitions whose equation lemmas are referenced by higher-concept proofs (`121` referrer
   declarations), showing why characterizing API lemmas must take priority over `@[expose]`.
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
  demonstrate `Values < Forms < Expressions < Resolution < Query < Mutation < Execution`,
  `Catalog < Resolution`, and `Bags < Query`. Additional concept edges observed **after seed
  assignment** (through non-anchor declarations or unanchored concepts) place `Bags < Certificates`,
  `Bags < Values`, `Values + Forms < Catalog`, `Certificates < Query`, and `Execution < Codec`.
  Keeping `Query < Mutation` for most mutation definitions (even though `2,061` could sit lower) and
  keeping `Certificates` apart from `Bags` are explicit **domain-design choices** so query evaluation
  is settled before write semantics and certificate search stays decoupled from core bag operations.
  The five small layers (`Certificates` `214`, `Codec` `271`, `Catalog` `371`, `Expressions` `410`,
  `Forms` `656` — `1,922` lines, `2.8%` of the non-example model) are kept as distinct type strata
  because `Catalog` depends on `Forms` before `Expressions` evaluates `Resolved.Expr` against
  `Catalog`, `Certificates` decouples certificate checks from `Bags`, and `Codec` isolates `Lean`
  transport dependencies; D4.1 and Phase 3a keep their overhead negligible by making `<Concept>.Exec`
  optional for small concepts and batching adjacent small concepts into combined PRs (owner decision
  11, 2026-12-09).

Listed from base to top; each directory imports only itself, `Init` (plus
`Lean.Meta.Tactic.Simp.RegisterCommand` in `Resolution/TracedAttr`, `Resolution/StatementAttr`, and
`Execution/StepRuleAttr` under [ADR 0006](adr-0006-model-boundary-and-execution-levels.md)'s narrow
exception for attribute registration, the same command module for the Resolution
proofs listed in ADR 0006, and `Lean` in `Codec/`), and directories in its allowed lower
concepts. Estimated code lines share each file's `scc` code lines proportionally across its
non-internal kernel declarations (`raw/concept-dag-audit.json`):

| # | Directory | Est. code lines (min files ≤350) | Allowed model imports | Semantic stratum and contents |
| :-: | :--- | ---: | :--- | :--- |
| 1 | `Bags/` | 2,405 (≥7; ≥10 w/ roles) | none | `ND`, `Bag`, `Ranked`, choice and window enumerators, canonical forms, bag and ranked laws. |
| 2 | `Certificates/` | 214 (≥1) | `Bags` | Choice combinators, certificate checks (`Certainty`), certificate laws (`CertaintyLaws`), search proposals. |
| 3 | `Values/` | 4,107 (≥12) | `Bags` | `Value`, `Value.store`, `Row`, `Affinity`, `Collation`, `Identifier`, operator/function/counter/profile enums and reserved-name predicates (`Comparison`, `ArithmeticOperator`, `CompoundOperator`, `Resolved.ScalarFunction`, `Resolved.DateFunction`, `Resolved.JsonFunction`, `TimeKeyword`, `CounterKind`, `Profile`), `Counters`/`Counts` and pure counter-read data helpers, `Value.compare` and `Resolved.rowOrder`, scalar arithmetic/comparison/truth/printf/pattern/UTF-8, date-time, and JSON/JSONB value operations (excluding `Expr`-level evaluation and `Lean` codec instances). |
| 4 | `Forms/` | 656 (≥2) | `Values` | Named `Forms/` rather than `Syntax/` (while keeping `Belay.Sqlite.Model.Syntax` and `Belay.Sqlite.Model.Resolved` Lean namespaces fixed) because it holds both unresolved SQL AST (`Syntax.*`, tokens, `ConflictAlgorithm`, `Syntax.ForeignKeyAction`, SQL rewrite edits) and the catalog-independent resolved expression, query, and policy forms (`Resolved.ConflictPolicy`, `Resolved.Expr`, `Resolved.Query`, `Resolved.PragmaRows`) referenced by `Catalog` constraints and generated columns, plus `Resolved.Expr`-level structural traversal predicates (`Resolved.Expr.any`, `Resolved.Expr.readsClock`, `Resolved.Expr.readsClockHere`, `Resolved.Expr.readsCounterHere`; `Resolved.Statement`-level clock and counter predicates live in `Resolution/` and `Execution/`). |
| 5 | `Catalog/` | 371 (≥2) | `Values`, `Forms` | `Catalog`, `CatalogTable`, indexes, views, `CatalogTrigger`, `CheckConstraint`, `GeneratedColumn`, `Database`, column affinities and defaults, and pure data-level row/NOT NULL/unique/primary-key constraint predicates on `Catalog` and `Database` (excluding query-evaluating pragmas, DDL transitions, and execution frame laws). |
| 6 | `Expressions/` | 410 (≥2) | `Catalog`, `Forms`, `Values` | Single-row `Resolved.Expr` evaluation (`Resolved.Expr.evaluate`, `Resolved.Expr.eval`, `Resolved.Expr.mayFailOn`, `Resolved.Expr.mustFailOn`), `Resolved.Fault`, `Resolved.SubqueryRun`, `Resolved.EvalContext` (taking `Counters` from `Values` and a caller-supplied `subqueries` callback), three-valued `Truth`, scalar/date/JSON call evaluation, and expression-congruence laws (`raw/concept-dag-audit.json` shows `Expressions` currently references only `Values` and `Forms`). |
| 7 | `Resolution/` | 10,216 (≥30) | `Expressions`, `Catalog`, `Forms`, `Values` | `Resolved.Statement`, `ResolveContext`, `ResolveState`, `Scope`, `PrepareError`, constant-folding (`constantCellTraced`, `assignedExpression`), single-statement name/scope/CTE/view/trigger-body/DDL/DML/pragma resolvers (`resolveStatement`, `resolveInsert`, `resolveUpdate`, `resolveDelete`, `resolveBodySelect`, `resolveBodyStatement`, `resolveProgram`, `resolvePragma`, `resolveAddColumn`), `@[statement_arms]` dispatch equations of `StatementArms`, `TracedAttr`, and `StatementAttr`. |
| 8 | `Query/` | 15,160 (≥44) | `Resolution`, `Expressions`, `Catalog`, `Forms`, `Values`, `Bags`, `Certificates` | `Resolved.Query.results`, `Resolved.Query.blockMeaning`, `Resolved.ExpressionRoot.answer`, query calm/quiet checks, aggregates and `sum` overflow, mutually recursive query-block, compound, window, and **subquery** evaluation and readiness (unifying `Queries/*` and `Schema/Dispatch`), read-only check pragmas (`Database.checkRows`, `Database.foreignKeyCheckRows`), and query-step finders under `Query/Finders/`. |
| 9 | `Mutation/` | 16,818 (≥49) | `Query`, `Resolution`, `Expressions`, `Catalog`, `Forms`, `Values`, `Bags` | Write effects and foreign-key phases, `INSERT`, `UPSERT` (`LiteralData.upsertRun`), `INSERT … SELECT`, `UPDATE`, `DELETE`, `RETURNING`, `RowFrame`, foreign-key counters and actions, trigger execution (`runPrograms`), `CREATE`/`DROP`/`ALTER TABLE` (including `ADD COLUMN` backfill and generated-column writes), stored-SQL text rewrites, and their database-validity and key-uniqueness preservation laws. |
| 10 | `Execution/` | 17,435 (≥50) | `Mutation`, `Query`, `Resolution`, `Expressions`, `Catalog`, `Forms`, `Values`, `Bags`, `Certificates` | `Connection`, `SqlState`, `Clock`, statement-level `Counters` transitions and execution laws, `Outcome`, `Output`, multi-statement script and schema-script resolution over `ResolveState` and `Catalog` (`resolveFrom`, `resolve`, `resolveSchema`, `resolveSchemaAndScript`), `Connection` step-output helpers (`resolvedStepOutput`), single-statement dispatch (`SqlState.statementRun`), multi-statement transitions (`advance`, `runSql`), `@[step_rule]` (`StepRuleAttr`), `Output.Permits` / `runScriptPermits` claims, two-state and frame laws, and conformance laws. |
| 11 | `Codec/` | 271 (≥1) | `Execution` and concepts below (plus `Lean`) | Separate Lake library target `Belay.Sqlite.Model.Codec` (not imported by `Belay.Sqlite.Model` or `Belay.Sqlite.Model.Exec`): `Lean.ToJson`/`FromJson`/`ToExpr` transport instances (`Codec`), `Json.Resolution`, and `ExecutionMessages`. |

**Navigation subdirectories inside the four large concepts (`59,629` of `68,063` proportionally
allocated lines, `87.6%`).** Rather than placing 30–50 files flat into one directory, the four large
concepts group their files into topic subdirectories **for human navigation only**. Unlike the
11-concept DAG, **imports between sibling topic subdirectories inside the same concept are not
ordered or checked by `tests/test_concept_dag.py`** (except `Query/Finders/`, which remains isolated
by `tests/model_finder_imports_test.py`, and `<Concept>/Internal/`, which remains private to
`<Concept>`): on `c26a6d55`, sibling topics inside each large concept have two-way kernel references
(for example, `Writes ↔ ForeignKeys ↔ Triggers ↔ Ddl` in `Mutation`, `Scope ↔ Select ↔ Write` in
`Resolution`, `Eval ↔ Calm ↔ Steps` in `Query`, and `State ↔ Dispatch ↔ Frame ↔ Claims` in
`Execution`), which is why each forms one concept stratum while Lean's file-level import DAG and
`<Concept>.Exec` vs. `*Laws.lean` enforce acyclicity and executable/law separation. Illustrative
navigation groupings (with non-internal kernel declaration counts on `c26a6d55`; exact subfolder
splits may be adjusted during Phase 3b merging):

- **`Resolution/` (`~10.2k` lines, `3,477` non-internal decls):** `Scope/` (`1,663` — scopes,
  errors, restrictions, traced attributes), `Select/` (`1,478` — `FROM`/`JOIN`/aggregate/subquery/CTE
  resolution), `Write/` (`175` — `INSERT`/`UPDATE`/`DELETE`/`RETURNING`/trigger-body resolution),
  and `Ddl/` (`161` — `CREATE`/`DROP`/`ALTER`/`PRAGMA` resolution and `StatementArms`).
- **`Query/` (`~15.2k` lines, `1,856` non-internal decls):** `Eval/` (`1,188` — query block,
  compound, window, aggregate, and recursive subquery evaluation), `Steps/` (`460` — bag-step
  soundness, completeness, and listing laws), `Calm/` (`164` — calm/quiet/readiness checks,
  `integrity_check`, `foreign_key_check`), and `Finders/` (`44` — certificate searchers exported only
  through `Belay.Sqlite.Model.Finders`).
- **`Mutation/` (`~16.8k` lines, `2,130` non-internal decls):** `Writes/` (`1,033` — `INSERT`,
  `UPSERT`, `UPDATE`, `DELETE`, `RETURNING`), `Ddl/` (`522` — `CREATE`/`DROP`/`ALTER TABLE`, `ADD
  COLUMN`, generated columns, SQL text rewrites, validity/uniqueness preservation), `ForeignKeys/`
  (`472` — FK phases, counters, and actions), and `Triggers/` (`103` — trigger program execution and
  frame laws).
- **`Execution/` (`~17.4k` lines, `1,323` non-internal decls):** `Dispatch/` (`650` — `statementRun`,
  `advance`, `runSql`, `@[step_rule]`), `State/` (`472` — `Connection`, `SqlState`, `Clock`,
  `Outcome`, `Output`, script/schema resolvers), `Claims/` (`108` — `Output.Permits`,
  `runScriptPermits`, conformance and counterexample laws), and `Frame/` (`93` — two-state, clock,
  counter, and read-frame laws).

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

#### 4. `packages/belay-core/Belay/Core/` (ADR 0037)

The new Lake package `belay-core` sits below all engine packages in this repository.
It imports no engine and adds no dependency on DBLib or Mathlib.

| Concept | May import from core | Owns |
| --- | --- | --- |
| `Belay.Core.Nondeterminism` | None | `ND`, total step relations, outcomes, traces, program execution, weakest preconditions and proof laws |
| `Belay.Core.Effects` | `Nondeterminism` | Capabilities, scoped internal programs, interpreters and their laws |
| `Belay.Core.Symbolic` | `Nondeterminism` | Representations of sets of concrete states and laws for their transformations |

This changes D2.1's assignment of `ND` to `Bags`. SQLite retains `Bags` and
`Certificates`. Both `Query` and `Mutation` can use `Effects.Program` without
importing `Execution`. `Query` owns row production. `Mutation` consumes it.
`Execution` interprets SQLite statements. The public `Sql` language remains in
the SQLite surface. Each engine keeps its language and its concrete symbolic
algorithms with the concepts that define their meaning. Share database semantics
only when the engines have an established common contract.

Amendment for review, 2026-12-26. [ADR 0037](adr-0037-nondeterministic-execution.md)
S0–S6 keeps the package and import directions above. Extend the existing
concepts without a new package.

| Owner | Responsibility |
| --- | --- |
| Core Effects | Typed requests, identity, origin, domains, handlers and simulation laws |
| Core Symbolic | Denotations, components, candidates, frontiers, generic frame and evidence laws |
| SQLite Bags | Permutations of occurrences, listed alternatives and assignment operations |
| SQLite Query | Production choices, read dependencies and frame laws |
| SQLite Mutation and Schema | Read and write dependencies, transformations and frame laws of their operations |
| SQLite Execution | System versions, component locations, transactions, dispatch, regrouping and proofs through history transitions |
| SQLite surface | Public exploration and verdict interface separate from application claims |

Keep engine policies beside their semantics. Combine the two Core
interfaces in their consumers. Retain the separation of executable and
proof code. The external checker selects work and manages recording
storage and recovery. Belay determines what the supplied evidence proves.

Apply D4 and D5 to core. Engine packages use public core facades. Extend
`tests/test_concept_dag.py` to check core dependencies and private boundaries
across packages. Extend the executable import and compiled proof checks through
core so that a core import cannot bring law modules into `Model.Exec` or
`Classify`. Apply the same D4.2 rules for compiler substitutions.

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
   rewriting inter-example imports to their `tests/model/` module names; as Phase 3a PRs convert
   each concept to `module`, `tests/test_model_examples.py` tightens package imports to allow only
   the public entrypoints `Belay.Sqlite.Model`, `Belay.Sqlite.Model.Finders`,
   `Belay.Sqlite.Model.Codec`, and `VerifierConformance` (alongside sibling `tests/model/` modules).
4. Following `docs/development/lean-simplification-goal.md`, the `8,542` lines moved from `packages/`
   to `tests/model/` are recorded as a **transfer** (zero line-reduction credit). Only net lines
   deleted across `packages/ + tests/` count toward the 45,000-line goal.

### D4. External concept facades, direct internal `*Laws` imports, and a law-free `Model.Exec` root

1. **Concept facades, optional `<Concept>.Exec` for small concepts, and direct internal `*Laws`
   imports (owner decisions 5 and 11, 2026-12-08 / 2026-12-09).** Every core model concept `<C>`
   (`1` through `10` in D2.1) provides a public concept facade `Belay.Sqlite.Model.<C>`. The six
   medium and large core concepts (`Bags`, `Values`, `Resolution`, `Query`, `Mutation`, `Execution`)
   also provide `Belay.Sqlite.Model.<C>.Exec` (`Defs`, `Choices`/`Eval` — operational types,
   decidable instances, and evaluators), while **a separate `<C>.Exec` facade is optional for small
   concepts (`< 1,000` code lines and `≤ 3` non-facade files: `Certificates`, `Forms`, `Catalog`,
   `Expressions`, and the separate `Codec` target)**: if a small concept has no `*Laws.lean` files
   (`Forms`), `<SmallC>.lean` itself serves directly as its executable entry point; if it has `1`–`2`
   executable files plus a `*Laws.lean` file (`Certificates`, `Catalog`, `Expressions`),
   `Belay.Sqlite.Model.Exec` and higher executable modules may either import `<SmallC>.Exec` or
   import `<SmallC>`'s executable module (`<SmallC>/Defs` or `<SmallC>/Eval`) directly instead of
   adding a two-line wrapper file. Import boundaries follow three rules:
   - **External packages (`packages/belay`, `packages/verifier-conformance`, `tests/`)** import
     only the four package roots (`Belay.Sqlite.Model`, `Belay.Sqlite.Model.Exec`,
     `Belay.Sqlite.Model.Finders`, `Belay.Sqlite.Model.Codec`), never leaf concept files.
   - **Executable modules inside `belay-sqlite-model` (`<HigherC>/Exec`, `Defs`, `Choices`,
     `Eval`)** import lower concepts only through `<LowerC>.Exec` (or `<SmallC>` / `<SmallC>`'s
     law-free executable module for small concepts without `<SmallC>.Exec`), keeping `Model.Exec`
     free of `*Laws` modules.
   - **Law modules inside `belay-sqlite-model` (`<HigherC>/*Laws.lean`)** may import specific
     `<LowerC>/*Laws` (and `<LowerC>.Exec` / `<SmallC>` executable) modules directly, subject to
     D2.1's allowed-concept DAG and an explicit prohibition in `tests/test_concept_dag.py` on
     importing another concept's `<LowerC>.Internal.*` modules directly (while Lean's `module`
     boundary blocks transitive visibility of `<LowerC>/Internal/*` through `<LowerC>` or
     `<LowerC>/*Laws`). Across all `854` theorem-declaring model modules on `c26a6d55`
     (`raw/concept-dag-audit.json`), an individual theorem-declaring module is referenced by a
     **median of `1` external model module (`max: 47`)**, whereas current model modules with
     cross-concept references to `<C>`'s source-written theorems (including prerequisite theorems)
     number `0` (`Forms`, `Execution`), `7` (`Certificates`), `8` (`Expressions`), `11` (`Catalog`),
     `27` (`Values`), `65` (`Bags`), `89` (`Resolution`), `92` (`Mutation`), and `101` (`Query`)
     across the 10 core concepts (and total cross-concept declaration referrers span `1` to `1,037`).
     Allowing direct internal `*Laws` imports (pruned with `lake shake`) avoids coupling
     higher-concept law files to unrelated `*Laws` siblings; exact rebuild differences will be
     measured on the converted layout.
2. **Classifier closure rule and sized law extraction.** `Belay.Sqlite.Model.Exec` `public import`s
   the executable entry points of the 10 core concepts (`<C>.Exec`, or `<SmallC>` / `<SmallC>`'s
   executable module where `<SmallC>.Exec` is omitted, excluding `Codec` and `Finders`), and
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
     theorems)** that the Phase 3a PRs split into `*Laws.lean`.
   **Rule before the amendment.** The classifier may import no `*Laws` module.
   Every source theorem in its model imports must be reachable through compiled
   kernel references from a source definition or a type-valued instance in the
   import closure of `Model.Exec`. This remains in force until approval and merge.

   **Executable proofs (proposed amendment, 2026-12-23).** Keep one definition
   when it is efficient and easy to reason about. When a measured cost justifies a
   second implementation, keep the specification and prove equality of the two
   functions for every input. Register the theorem with `@[csimp]`. For example,
   an integer comparison can use the order on integers while the specification
   uses a common scale for integers and real numbers. All other value pairs must
   retain the specified behavior.

   The compiler uses a substitution when it compiles later callers. The kernel
   terms of those callers still refer to the specification. Put the proof and
   registration in the owning concept before the callers that need them. Import
   a separate implementation module there if necessary. Keep ordinary laws in
   `*Laws.lean`. D2, D4.1 and D5 still apply.

   **Amended mechanical rule.** No `*Laws` module may enter the import closure of
   `VerifierConformance.Classify`. Every source-written model theorem in that
   closure must be reachable through zero or more compiled type or body
   references from one of these roots in the import closure of `Model.Exec`:

   - A source definition, including a typeclass instance whose type is in `Type`.
   - A source theorem that Lean records as a global compiler substitution in
     the module that defines the theorem. Local, scoped and downstream
     registrations do not qualify.

   This includes private theorems and proposition-valued instances in the
   checked set. The exporter identifies source declarations by their source
   ranges and unmangled names. It reads registrations from compiled modules.
   The classifier follows references by kernel name, including through generated
   declarations. An unrelated proof still fails the check. The reachability
   check establishes eligibility. Verify the effect on compiled callers with
   a benchmark against the same inputs.

   *Pilot gap in `E-MOD1` (archived review pilot P2 on `uwovltuu`):* Starting from P2's broader
   pilot roots (all non-theorem constants in `Classify`'s model import closure) over its `!internal`
   subset (`38` public theorems and `Prop` instances in `E-MOD1`'s `Bags/{Defs,Choices,Eval}`,
   excluding Lean's mangled `_private.*` names), P2 reached `34` of `38` and found **`4` unreached
   declarations that must move to `Bags/*Laws.lean`** when the `Bags` PR lands: `Bag.card_ofList`
   and `Bag.ofList_append` (used only by `Bags/*Laws`), `ND.ext` (used by proofs and by
   `ND.instLawfulMonad` in `Bags/Defs`), and `ND.instLawfulMonad` (a `Prop` typeclass instance used
   only in proofs — including proofs inside mixed non-`Classify` modules such as
   `Queries.Steps.BlockCertainty` and `Queries.Steps.BlockListing`, which import `Bags` when
   `ND.ext` and `ND.instLawfulMonad` move together to `Bags/BagLaws.lean` in the `Bags` PR). The
   exact D4.2 check
   (starting strictly from non-theorem definitions and `Type`-valued instances of `Model.Exec`, and
   including source-written `private theorem` declarations) must run on `Bags` before declaring the
   `34` reached declarations compliant or the `4` moves exhaustive. Once all core concepts are
   converted, `EARLIER_LAW_MODULES` in `tests/model_run_imports_test.py` is deleted (empty) and the
   check covers the entire `Belay.Sqlite.Model` prefix.
3. **Four Lake roots and auto-synced sorted `globs` in `packages/belay-sqlite-model/lakefile.toml`.**
   - `globs` keeps explicit sorted module names so native link order stays independent of filesystem
     enumeration order, **but manual manifest editing stops in Slice 1**: `tools/sync_model_lakefile.py`
     generates the lexicographically sorted `globs` list from tracked package files, and
     `tests/test_model_package.py` verifies exact equality (`1,477` entries on `main` at `6cc78de7`,
     up from `1,476` on the `c26a6d55` audit snapshot, shrinking as examples move and concepts
     consolidate).
   - Once all 11 model concepts are converted, the `34` ad-hoc `roots` of `Belay.Sqlite.Model`
     collapse to `Belay.Sqlite.Model` (`10` core concept facades), `Belay.Sqlite.Model.Exec`
     (executable entry points of the `10` core concepts), and `Belay.Sqlite.Model.Finders`, plus the
     `Belay.Sqlite.Model.Codec` library target (which loses its two `*StatementExamples` roots in
     Slice 2 and collapses to single root `Belay.Sqlite.Model.Codec` in Phase 3a).

### D5. Bottom-up Lean `module` adoption with hidden bodies by default and `import all`

1. **Package scope (owner decision 6, 2026-12-08).** Every `.lean` file in
   `packages/belay-sqlite-model` and `packages/verifier-conformance` starts with `module`. Because
   plain files can import `module` files and `Belay.Sqlite.ProofCost` plus the surface command and
   tactic elaborators are plain metaprograms, `packages/belay`, `packages/belay-sqlite-text`, and
   `tests/` remain plain files in this ADR.
2. **Exposure and visibility rules inside `module` files, with characterizing laws preferred over
   `@[expose]` (owner decision 8, 2026-12-08; refined 2026-12-09):**
   - **Hidden bodies by default with `import all` in same-concept `*Laws.lean` files.** Executable
     evaluator files (`Choices`, `Eval`, and `Codec` helpers) use plain `public section` (without
     `@[expose]`). Ordinary `module` importers must reason through the public API.
     Same-concept law files can use `import all` to prove that API from the definitions.
     Pilots P4 and P7 validated this arrangement for `Bags` and `Certificates`. The rule
     governs visibility. It gives no bound on which modules Lake rebuilds after a body edit.
   - **Strict order of preference — characterizing API lemmas first, `@[expose]` last.** Following
     Lean core and Mathlib practice, unfolding a lower-concept definition from a higher concept via
     `simp [f]` or equation lemmas (at least `37` lower-concept definitions at baseline per archived
     pilot P8) is resolved **first by providing a public characterizing lemma in
     `<LowerC>/*Laws.lean`** — for example, in pilot P7 `Certificates` needed `Ranked.windowLists`
     only because a proof unfolded it with `simp`, where a public `windowLists` lemma
     (`windowLists_cons` already exists in `Bags/Internal`) keeps `Ranked.windowLists` hidden.
     `@[expose]` is reserved strictly for:
     1. type-level definitions in `Defs` (inductives, structures, `Quotient`/`Monad` definitions
        unfolded in signatures), and
     2. an **explicitly documented list of definitions where cross-concept kernel or definitional
        reduction is required** (`decide` / `decide +kernel`, `rfl`, or Verso `{assert}`), each
        carrying a one-line comment explaining why a characterizing lemma cannot substitute.
     Local non-prerequisite helpers stay outside `public section` (module-private).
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
     runs at the end of each model concept PR to prune unused imports.
   - **Phase 4 import checks (owner amendment, 2026-12-19).** Lean 4.34.1 restricts
     `lake shake` to files using `module`. Keep the surface files plain. Inspect their
     compiled dependencies for redundant imports, validate removals with focused Lake
     rebuilds and check the resulting import graph. Keep the required package boundaries.

### D6. No shims, Nix type+value fingerprint preservation, and unreached-law audit

1. **No compatibility shims and synchronized anchors.** By R4, replaced micro-files and old division
   paths are deleted in the PR that replaces them; no re-export alias modules are left at old paths.
   Each PR updates `lakefile.toml` (via `tools/sync_model_lakefile.py`), `conformance/*_mutants.py`,
   `conformance/coverage_catalog.py`, and affected documentation paths in the same commit.
2. **Declarative declaration-preservation check via a fixed-size SHA-256 digest and exception
   manifest (R20).** Archived pilot P3 (`experiments/adr36-review-pilots/p3_declaration_values.lean`,
   `raw/p3-whole-model.txt`) demonstrated that a ~100-line Lean exporter computes normalized type
   and unerased value hashes across all `13,308` baseline model declarations retained by its
   helper-name filter (`!isHelper`, which includes generated eliminators such as `SortOrder.rec` and
   `SortOrder.casesOn`) in **`~6 s`** (`0.9` MB four-column output; across two revisions differing in
   `101` model files, `13,303` shared declarations showed `5` observed fingerprint differences — `1`
   type and `3` values in edited files plus `1` tactic-proof subterm difference in
   `Ranked.decidableForallArrange`, which motivates requiring `Prop` proof-subterm erasure in the
   production checker — alongside `5` declarations present only before and `2` present only after),
   and pilot P8 verified that **no two of the `126` private source declarations share a user name**
   (`0` collisions with private or public names). Rather than fixing an exporter algorithm in this
   ADR or committing `~0.9+` MB full baseline tables per PR, this ADR specifies the **required
   preservation property** and leaves the exporter/checker implementation to Slice 1's task file:
   - **Required property:** In the target compiled package (plus `modelExamplesPackage` in Slice 2),
     (i) no two private declarations share a namespace-qualified user name, and (ii) the one-to-one
     inventory of all exported declarations (every `ConstantInfo` kind) and all source-written
     non-exported declarations — characterized by `(userName, package, visibility, kind,
     normalizedTypeHash, proofErasedValueHash, constructorSignatures, collectAxioms)` — is
     **unchanged relative to the PR's parent revision** after the generated-name normalization of decision 16, except for declarations explicitly listed in
     that PR's visibility/transfer manifest (`newlyHidden` changing `visibility` from exported to
     non-exported within the same package while preserving all other fields, `movedToExamples` moving
     from a production package to `modelExamplesPackage` in Slice 2 while preserving its name and all
     fingerprints, and `newlyAdded` for intentionally added declarations).
   - **Owner decision 16 (2026-12-17).** Compare compiler-generated universe parameters by
     binding position and generated macro handlers by stable identity across module moves.
     Keep the parameter uses, parser identity and handler computations in the comparison.
     For Lean's generated simp and simproc registrations, replace only the owning module
     in the hygienic names of the extension and its initializer, including the matching
     extension name argument of the registration call. Keep the attribute, registration
     kind, namespace, scope numbers, description and all other arguments in the comparison.
     **Phase 4 extension (owner amendment, 2026-12-19).** Treat the module component
     of generated tactic elaborator, label extension and initializer names the same way.
     Recognize handlers and initializers from Lean's registration tables. Preserve parser
     keys, ordinals, scopes, registration arguments and bodies. In a trace or attribute
     registration, normalize the initializer's own name only in its reference slot.
     For pre-resolved syntax quotations, remove only the owner module of an authored
     private declaration in the selected package. Keep its private identity, qualified
     user name and declaration fingerprint. Other name literals remain unchanged.
     Reject ambiguous identities. Use the same exporter on both revisions when changing
     normalization. Keep historical manifests with their original revisions.
   - **Fixed-size SHA-256 digest in Nix (`declarationFingerprints` + `declarationPreservation`),
     recorded-base diff on failure:** `declarationFingerprints` is keyed narrowly on `leanToolchain`,
     the exporter script, and the compiled package derivations on `LEAN_PATH` (R20). To keep the Nix
     check pure and offline without committing megabyte full-inventory tables across 16+ PRs, each
     restructure PR commits `plans/<pr>-preservation.json` (derived from its parent revision
     `baseRevision`, recorded in the manifest and never overwritten at PR completion) containing a
     **fixed-size SHA-256 digest** plus the exception list (`newlyHidden`, `movedToExamples`,
     `newlyAdded`). Only the digest has fixed size. Slice 2 listed the example transfers.
     The eight Phase 3a manifests recorded 489 additions in total, up to 204 in one PR.
     The manifest records the raw digest of all parent rows. The checker requires
     each listed addition to exist and removes its rows. It restores the parent visibility for
     each listed private declaration and the parent package for each listed example transfer.
     Each listed change must match a post-PR row. The digest of the restored rows must equal
     the parent digest, so a change to the type or computation of a transferred declaration fails.
     On a mismatch during development,
     the local diff helper compares the working tree against the manifest's recorded `baseRevision`
     (not `@-`, which may be an earlier commit within a multi-commit PR) and prints the exact
     changed declarations.
3. **Unreached-law audit check with fixed compiled roots, and pure restructure PRs (owner decisions 9
   and 12, 2026-12-08 / 2026-12-09).** Archived pilot P5 (`experiments/adr36-review-pilots/README.md`)
   measured `3,138` non-example authored model theorems (`42,668` code lines) on `uwovltuu`: **`1,541`
   theorems are unreached from compiled kernel references of downstream packages and model examples
   alone**, and **`601` theorems (`7,186` code lines, `16.8%` of theorem lines)** remain unreached
   even after also adding model attributes and text-token matches in `tests/*.lean` and documentation
   (largest groups: `Queries.Steps` `115` / `2,165` lines, `Schema.Rows` `72` / `1,015`,
   `Queries.Evaluation` `121` / `755`, `Schema.Ddl` `50` / `577`, `Programs.Scripts` `47` / `561`).
   Slice 1 adds a cacheable Nix audit target (`unreachedModelLaws`, reusing `theoremDependencies`,
   and extended with `modelExamplesPackage` in Slice 2) with **fixed primary consumer roots**:
   1. compiled kernel references from `belay-sqlite-text`, `belay`, `verifier-conformance`, and (from
      Slice 2 onward) `tests/model` (`modelExamplesPackage`);
   2. compiled kernel references from non-theorem executable definitions and `Type`-valued instances
      in `belay-sqlite-model`; and
   3. registration on a model attribute (`@[simp]`, `@[traced]`, `@[traced_arms]`, `@[traced_drop]`,
      `@[statement_arms]`, `@[step_rule]`, or typeclass `instance`). Under the proposed D4.2
      amendment, include global `@[csimp]` registrations in the defining module.
   Text mentions in standalone `tests/surface/**/*.lean` files and documentation are reported in a
   separate diagnostic column and **do not by themselves count as a consumer** (a standalone test that
   only names an otherwise unused internal lemma does not shield both from cleanup). **Restructure PRs
   (Phases 3a, 3b, and 4) remain pure moves (`0` law deletions)** so D6.2 fingerprints stay 1:1
   verifiable; deleting unreached laws — or retaining them with an explicit capability-baseline reason
   (such as `"part of the public operator law set for M01–M13"` under
   `docs/development/lean-simplification-goal.md`) — happens in separate non-preservation PRs
   (either in the optional pre-Phase-3a Stage 2b pruning pass per owner decision 15, or in follow-up
   PRs per concept after ADR 0036 completes).

## Order, sizing, and exclusive-focus policy

On `c26a6d55`, non-example `belay-sqlite-model` holds `68,155` non-root code lines (`68,336` with
`Belay/Sqlite/Model.lean`; **`~28×` `Bags`'s `2,441` lines**, where `E-MOD1` took `2` coder runs
primarily because file and namespace merging requires design judgment whereas relocation and `module`
conversion are largely mechanical), includes `96` mixed-concept files requiring splits, and removes
`137` standalone theorems from `Classify`'s closure (`2` theorem-only modules / `4` theorems plus
`51` mixed modules / `133` theorems). All prerequisites from the earlier pre-freeze gate are now
satisfied: **ADR 0035 Slices 3–4 (`#533`) merged to `main` (`6cc78de7` on 2026-12-09**, adding one
model `.lean` file in `Queries/Steps/` relative to the `c26a6d55` audit snapshot — `1,476 → 1,477`
`globs` entries, inside the existing `Query/` stratum), and **issue `#531` and ADR 0035 Slice 5
were explicitly deferred by the owner on 2026-12-08**
(`plans/20261130-composable-bag-results.status.md`). By owner decisions 7, 10, 11, 13, and 14
(2026-12-08 / 2026-12-09):

- **Exclusive repository focus until ADR 0036 completes:** Once this ADR merges, no concurrent
  feature or model implementation work (including the [single SELECT evaluator proposal](https://github.com/vihren-dev/belay/pull/550))
  runs until all five stages below have merged.
- **Phase 3a and Phase 3b remain separate stages for single-concern diffs:** Even with exclusive
  focus removing competing branches, **Phase 3a** (`8` mechanical relocation + closure/concept split
  + `module` conversion PRs, small concepts batched, estimated at `~8–12` coder runs, with `0` file
  merging) stays separate from **Phase 3b** (per-concept intra-concept file and namespace merging to
  `≤ 350` lines), accepting a second path update across `conformance/*_mutants.py`,
  `conformance/coverage_catalog.py`, and direct `*Laws` imports so mechanical moves/visibility
  changes never mix with judgment-heavy file consolidation in the same PR.

Work lands in five core stages (plus optional Stage 2b, all covered by the exclusive-focus window),
each PR with its own task and status files in `plans/` and passing all Nix suites, frozen corpus
verdicts, and (for every preservation stage, i.e., all stages except the optional non-preservation
Stage 2b deletion PR) D6.2's fingerprint digest check:

1. **Slice 1 — Guardrails, line-limit rule, auto-synced `lakefile.toml`, Nix fingerprint-digest &
   unreached-law derivations, and `module`-ready tooling.**
   Amend `review-checklist.md` R12 and `AGENTS.md` (D1); add `tools/sync_model_lakefile.py` and the
   sorted-`globs` equality check in `tests/test_model_package.py` (D4.3); add the fingerprint
   exporter, digest/manifest checker, parent-revision diff helper, and cacheable
   `declarationFingerprints`, `declarationPreservation`, and `unreachedModelLaws` Nix derivations in
   `build-support/` (D6.2, D6.3, R20); land the generic `module`-ready reader and parser updates from
   `E-MOD1` (`PublicDocInventory`, `ProofCostModuleData`, `test_model_ownership.py`,
   `model_finder_imports_test.py`, and generic `module`/`isExported` parsing in
   `model_run_imports_test.py` and `test_model_package.py`); add `tests/test_concept_dag.py`
   ratcheting current directory edges and banning cross-concept `Internal.*` imports.
2. **Slice 2 — Extract `249` model and conformance example modules to `tests/model/` (D3).**
   Move all `239` model example modules (`8,376` code lines, including `Queries/Fixtures/*` and
   `Values/Json/ExampleSupport.lean`) and `10` conformance example modules (`166` code lines: `7`
   `*Examples.lean` plus `3` `#guard`-only `VerifierConformance/*/QueryOutputs.lean`) into
   `tests/model/`; add `VerifierConformance.lean` to `packages/verifier-conformance/lakefile.toml`
   `roots`; add `tests/model/lakefile.toml`, the `modelExamplesPackage` Lake derivation in
   `build-support/default.nix` (over `leanToolchain`, `modelPackage`, and `verifierConformance`),
   wire `modelExamplesPackage` into `unreachedModelLaws`, and add `tests/test_model_examples.py` in
   `tests/nix_suites.json`. Record the exact transferred `scc` line count (`8,542` on `c26a6d55`) in
   `docs/development/lean-simplification-goal.md`.
2b. **Pre-Phase-3a unreached-law pruning (owner decision 15, 2026-12-10; optional non-preservation PR, exempt from D6.2's digest check).**
   Before Phase 3a PR #1 (`Bags`) starts, delete strictly unreferenced model theorems identified by
   `unreachedModelLaws`, preserving the full retention set of owner decision 15 (including all
   consumer/tactic/test/doc references, transitive helpers, and capability-baseline laws for
   `S01–S17` and `M01–M13`), and record the post-deletion Nix `declarationFingerprints` digest as
   the starting hash-chain base for Phase 3a PR #1 (`Bags`).
3. **Phase 3a — Mechanical concept relocation, closure/concept splits, and `module` + hidden-body
   conversion (`8` bottom-up PRs; no file merging).**
   Land `8` independently revertible bottom-up PRs batching the five small concepts with adjacent
   strata (owner decisions 10, 11, 13, and 14):
   1. `Bags` (moving the `4` unreferenced theorems identified by P2 to `Bags/*Laws.lean` and hiding
      `Choices`/`Eval` bodies with `import all`),
   2. `Certificates + Values`,
   3. `Forms + Catalog + Expressions`,
   4. `Resolution` (dropping `Queries.Preparation.ConditionalCreation` from executable imports),
   5. `Query`,
   6. `Mutation`,
   7. `Execution` (dropping `Programs.Scripts.SqlCounted` from executable imports), and
   8. `Codec + VerifierConformance` (flat `VerifierConformance/` plus `VerifierConformance.lean` and
      `ConformanceRunner.lean`; collapsing `packages/belay-sqlite-model/lakefile.toml` `roots` to the
      four roots of D4.3; deleting `EARLIER_LAW_MODULES` in `tests/model_run_imports_test.py` in
      favor of D4.2's compiled reachability check; tightening `tests/test_model_examples.py` to the
      four public entrypoints; and flipping `tests/test_concept_dag.py` to require **0** concept-DAG
      cycles across `belay-sqlite-model` and `verifier-conformance`).
   Each Phase 3a PR relocates files into their target concept directories (and navigation
   subdirectories), splits only the mixed-concept and mixed-`Classify`-closure files, adds `module`
   + hidden bodies + `import all` + characterizing lemmas / minimal `@[expose]`, runs `lake shake`,
   updates mutant/coverage paths once, and passes D6.2 (`0` law deletions).
4. **Phase 3b — Intra-concept file and namespace merging to `≤ 350` code lines (per concept).**
   In standalone per-concept PRs (consolidating files inside `<Concept>/` and updating any
   higher-concept `*Laws.lean` direct imports of removed `<Concept>/*Laws` module names per D4.1
   together with `lakefile.toml` `globs`, `conformance/*_mutants.py`,
   `conformance/coverage_catalog.py`, and affected documentation paths per D6.1), merge micro-files
   and duplicate `namespace`/`variable` wrappers, re-run
   `lake shake`, and pass D6.2's digest check (`0` law deletions; unreached non-capability laws are
   pruned in separate D6.3 follow-up PRs after ADR 0036 completes).
5. **Phase 4 — Reorganize `packages/belay` into its 6 user-DSL concepts (D2.2).**
   Consolidate the `347` surface module and tool files (keeping `packages/belay/lakefile.lean` at
   the package root) into `Syntax`, `Program`, `Claims`, `Tactics`, `Check`, and `ProofCost`
   (`≤ 350` code lines, merged namespaces, unchanged declaration names, plain files importing
   `Belay.Sqlite.Model` and `Belay.Sqlite.Model.Codec`), check imports as specified in D5.3, verify D6.2 fingerprints,
   align `tests/surface/` imports, and flip `tests/test_concept_dag.py` to require **0** directory
   cycles across `packages/belay`.

*Note on transient rebuilds during Phase 3a:* While lower concepts are `module` files and upper
concepts are still plain files, editing a proof or hidden body in a converted concept rebuilds plain
importers above it (as measured in `E-MOD1`). Completing Phase 3a establishes the full `module` graph
across `belay-sqlite-model` and `verifier-conformance`.

## Consequences

- **Comprehension and navigation.** Phase 4 ended with 639 tracked Lean files in
  `packages/` at `3291cbce`, above the 350–400 projected. The model directory went
  from 1,408 files to 448 during Phase 3b, above the 250–300 projected. The model
  keeps executable and proof imports separate across ten core concepts and `Codec`.
  Phase 4 replaced 344 nested surface files with 129 across six concepts.
- **Measured line effect through Phase 4.** The
  [simplification record](../development/lean-simplification-goal.md) counts all maintained
  Lean with `scc` 3.7.0. The pilot projection of 3,900 fewer model lines and 5,100–5,500
  fewer package lines missed the cost of the new module boundaries. Moving 8,542 lines
  to tests earned zero credit. From the post-pruning baseline at `90041f96` to Phase 3b,
  package code grew by 4,334 lines. Phase 4 then removed 1,087 package lines.
  Across all scopes Phase 3a added 17,667 lines, Phase 3b removed 13,297 and Phase 4
  removed 1,060. The Phase 4 total of **123,646** includes the comparison tools.
  That is **3,310 more** than the post-pruning 120,336, **2,049 more** than the
  121,597 at the start of the stack (`6cc78de7`) and **2,320 more** than the
  earlier ADR 0035 milestone of 121,326. The reorganization earned no net
  progress toward 45,000.
- **Capability effects.** This ADR plans no capability losses relative to its pre-PR baseline
  (`S01–S17`, `M01–M13`). D6.2's proof-erased value-hash digest check catches silent evaluator-body
  changes mechanically in addition to type and axiom preservation; each milestone recorded in
  `docs/development/lean-simplification-goal.md` still assesses affected capability groups under the
  goal's full retention rules (native conformance, kernel proofs, checked documentation, and client
  applications), **marking any group whose full retention audit is not re-run at that milestone as
  `unknown`** per the goal's scoring rules.
- **Incremental proof-body and hidden-body replay (measured 2026-12-19).** The pilots
  projected that a theorem proof edit or a hidden definition edit would rebuild only the
  defining module and, for hidden definitions, same-concept law files with `import all`.
  The [full Phase 3a measurement](../../plans/20261218-adr36-phase4-surface.status.md#phase-3a-rebuild-measurement)
  at `d93adc33` found that changing the proof of `Ranked.canon_nil` rebuilt one
  model module and no conformance modules. Editing the hidden body of `Ranked.canon`
  rebuilt 624 model modules and all 22 conformance modules (646 of 1,431).
  Encapsulation therefore provides no general bound on rebuilds. Three limits apply to these observations.
  1. **Model and conformance builds only:** `packages/belay` (`347` files at Phase 3a) and `tests/` remain plain
     files, so `just dev-build` (which builds the model, text, conformance, and surface packages)
     still rebuilds plain `packages/belay` importers after a model edit, and test or
     `modelExamplesPackage` checks still rebuild plain `tests/` importers until surface `module`
     adoption is decided.
  2. **Proof bodies and hidden bodies only:** adding a new public theorem, changing a theorem
     signature, or editing an explicitly `@[expose]` definition updates exported `.olean` data and
     recompiles importers of that module (narrowed across concepts by D4.1's direct `*Laws` imports
     and D5.2's preference for characterizing lemmas over `@[expose]`).
  3. **Scope of the sample.** The two edits were in `Bags` on the Phase 3a layout.
     Phase 3b changes module boundaries. These counts describe the sampled modules
     and edits only. They do not predict clean-build times.
- **Decoupled classifier and mutant builds (no clean-build speedup).** Clean `Classify` build CPU
  time did not materially change in `E-MOD1` (`312.1 s → 307.1 s`), `.olean.private` loading in a
  `module`-converted conformance package was not measured, and `Bags`'s `88%` public `.olean` byte
  reduction (`5.16 MB → 0.64 MB`) reflects the repository's most law-heavy leaf concept rather than
  a uniform model-wide ratio. The concrete gain of `Belay.Sqlite.Model.Exec` is **decoupling
  `VerifierConformance.Classify` and mutant builds from `*Laws.lean` edits**.
- **Execution cost, exclusive-focus window, and two-pass mutant-anchor updates.** All five stages
  run under exclusive repository focus (no concurrent feature branches). Relocating `~68.2k`
  non-root non-example model lines (`~28×` `Bags`), splitting mixed-concept and mixed
  `Classify`-closure files, and rerouting the `2` theorem-only `Classify`-closure modules runs in
  `8` mechanical relocation + `module` PRs in Phase 3a (estimated at `~8–12` coder runs), while
  judgment-heavy file and namespace merging runs in focused per-concept PRs in Phase 3b — at the
  accepted cost of updating file paths in `conformance/*_mutants.py`,
  `conformance/coverage_catalog.py`, and direct `*Laws` imports twice (once on Phase 3a relocation
  and once on Phase 3b intra-concept merging).

## Alternatives considered

**Keep `< 200` physical lines, or cap at `220` `scc` code lines.** Rejected: `< 200` physical lines
penalizes Verso docstrings and created 1,896 ~40-line micro-files. `E-MOD1` tested `220` `scc` code
lines and showed that 7 of 12 files hit `216`–`220` lines across 7 separate law files; `350` lets
cohesion set file boundaries while keeping files under ~500 physical lines.

**Use blanket `@[expose] public section` on all executable `Choices`/`Eval` files.** Rejected after
the second external review (owner decision 8, 2026-12-08). Blanket exposure lets
ordinary importers depend on implementation details. Pilot P4 built `Bags` across all
four packages using hidden bodies and `import all` in same-concept law files. Its
rebuild results were specific to the probe (see [Consequences](#consequences)).

**Delete unreached laws inline during concept restructure PRs.** Rejected after the second external
review (owner decision 9, 2026-12-08): mixing law deletion into file-consolidation PRs weakens
1:1 D6.2 fingerprint review. Adding the unreached-law audit check in Slice 1 and pruning unreached
non-capability laws in separate follow-up PRs keeps restructure PRs mechanically auditable.

**Group concepts 1–11 into two monolithic slices, or combine relocation, `module` conversion, and
file merging into single-pass PRs.** Rejected after the second and third external reviews and
post-ADR-0035 scheduling review (owner decisions 10, 11, 13, and 14, 2026-12-08 / 2026-12-09): two
multi-concept slices are too large to review or revert, and mixing mechanical relocation + `module`
visibility changes with judgment-heavy file and namespace merging in the same PR complicates
generation and review across `~68.2k` model lines (`~28×` `Bags`). Even under exclusive repository
focus, batching adjacent small concepts into `8` mechanical relocation + `module` PRs (Phase 3a) and
performing intra-concept file merging in separate per-concept PRs (Phase 3b) keeps every PR small
and single-concern.

**Commit megabyte declaration-fingerprint baseline files per PR and fix an 80-line exporter algorithm
in the ADR.** Rejected after the third external review (2026-12-09): pilot P3 hashes all `13,308`
model declarations in `~6 s` (`0.9` MB), and pilot P8 confirmed `0` duplicate private user names.
Stating the declarative preservation property in D6.2 and committing one fixed-size SHA-256 digest +
exception manifest per PR avoids ~15 MB of full-table snapshot churn while keeping Nix checks pure
(R20).

**Force internal cross-concept `*Laws.lean` files to import coarse `<Concept>` facades.** Rejected
after external review (owner decision 5, 2026-12-08): `raw/concept-dag-audit.json` shows that an
individual theorem-declaring module today is referenced by a median of `1` external model module
(`max: 47` across `854` theorem-declaring modules), whereas the current model modules referencing
any source-written theorem of `<C>` (including prerequisite theorems in `<C>.Exec`) number `65`
(`Bags`), `89` (`Resolution`), `92` (`Mutation`), and `101` (`Query`) (`0` to `101` across all 10
core concepts, and `1` to `1,037` total cross-concept declaration referrers). Keeping `<Concept>`
and `<Concept>.Exec` for external packages and `Exec` strata while letting `*Laws.lean` import
specific lower `*Laws` modules (minimized with `lake shake`) avoids coupling higher-concept law
files to unrelated siblings without claiming an unmeasured rebuild count before Phase 3a completes.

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
model-internal encapsulation. The sampled proof edit benefited from this layout.
The sampled hidden-body edit still reached other concepts.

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
  elaborators) and `packages/belay-sqlite-text` to Lean's `module` system to study whether
  `just dev-build` can reuse surface modules after model edits.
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
7. **Slice gating and model freeze (Order, 2026-12-08; superseded by decision 14 on 2026-12-09):**
   Allow Slices 1 and 2 to land before a model freeze, and gate Phase 3 on a model-branch freeze
   after ADR 0035 Slice 4 (`#533`), issue `#531`, and ADR 0035 Slice 5.
8. **Hidden bodies by default with `import all` (D5.2, 2026-12-08):** Default executable evaluator
   files (`Choices`, `Eval`) to hidden bodies (`public section`, no `@[expose]`) with `import all`
   in same-concept `*Laws.lean` files, exposing only type-level `Defs` and a documented list of
   cross-concept reduced definitions.
9. **Unreached-law audit check and pure restructure PRs (D6.3, 2026-12-08; refined by decision 15 on 2026-12-10):** Add the cacheable
   unreached-law audit check in Slice 1, keep concept restructure PRs pure fingerprint-verified
   moves (`0` deletions), and delete or justify unreached non-capability laws in separate follow-up
   PRs per concept.
10. **Bottom-up concept PRs instead of two monolithic slices (Order, 2026-12-08; freeze clause
    superseded by decision 14 on 2026-12-09):** Replace two multi-concept slices with small
    bottom-up concept PRs mechanically verified by D6.2 type+value fingerprints (originally gated
    on the post-ADR-0035 freeze).
11. **Small-concept handling and `Forms/` naming (D2.1, D4.1, Order, 2026-12-09):** Keep the 11
    type-stratum directories, rename stratum #4 from `Syntax/` to `Forms/` (since it holds both
    `Syntax.*` and catalog-independent `Resolved.Expr`/`Resolved.Query`, while keeping Lean
    namespaces fixed), make `<Concept>.Exec` optional for small concepts (`< 1,000` lines / `≤ 3`
    files), and batch adjacent small concepts into `8` Phase 3a PRs.
12. **Fixed compiled consumer roots for `unreachedModelLaws` (D6.3, 2026-12-09):** Define primary
    consumer roots as compiled references from `belay-sqlite-text`, `belay`, `verifier-conformance`,
    `tests/model` (`modelExamplesPackage`), model executable definitions, and model attributes
    (`@[simp]`, `@[traced]*`, `@[statement_arms]`, `@[step_rule]`, `instance`); report standalone
    `tests/surface` and doc text mentions separately so they do not by themselves shield an unused
    law from cleanup.
13. **Two-stage Phase 3a / 3b separating relocation from merging (Order, 2026-12-09; refined by
    decision 14):** Separate mechanical concept relocation, mixed/closure file splits, `module` +
    hidden-body conversion, and `lake shake` (`8` PRs in Phase 3a) from per-concept file and
    namespace merging to `≤ 350` lines (Phase 3b, accepting a second mutant-path update for merged
    files).
14. **Exclusive focus after ADR 0035 merge, retaining separate Phase 3a and 3b (Order,
    2026-12-09):** With ADR 0035 Slices 3–4 (`#533`) merged to `main` (`6cc78de7`) and `#531` plus
    ADR 0035 Slice 5 deferred (`2026-12-08`), once this ADR merges, run no concurrent feature or
    model work until all five stages of ADR 0036 merge, while keeping Phase 3a (mechanical
    relocation + `module`) separate from Phase 3b (intra-concept file/namespace merging) so each PR
    has a single review concern.
15. **Pre-Phase-3a pruning of strictly unreferenced model laws (D6.3, Order, 2026-12-10):** After
    Slice 2 and before Phase 3a PR #1 (`Bags`), allow a dedicated non-preservation PR to delete
    strictly unreferenced model theorems (preserving every law referenced by compiled packages,
    `tests/model`, `packages/belay` tactic `Name` literals, `tests/surface`, `tests/*.py`, docs,
    their transitive helpers, and any capability-baseline laws required for `S01–S17` / `M01–M13`)
    so Phase 3a does not relocate or convert dead laws. Phase 3a PR #1 starts its D6.2 hash chain
    from the post-deletion Nix `declarationFingerprints` digest.
16. **Generated names (D6.2, 2026-12-17).** Normalize hygienic universe parameters and
    compiler-generated macro handlers across module moves. Keep their uses and computations
    in the comparison. The first affected move is Certificates and Values. Extend this rule
    to the generated extension and initializer names of simp and simproc registrations in
    Resolution. The comparison still checks each registration and its computation.
    On 2026-12-19 the owner extended D6.2 to cover registered tactic elaborators,
    label extensions, generated initializers and private targets in syntax quotations.
