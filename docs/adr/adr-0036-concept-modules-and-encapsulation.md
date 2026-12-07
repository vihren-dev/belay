# ADR 0036: Concept modules and Lean module boundaries

Date: 2026-12-07. Status: ACCEPTED by the owner on 2026-12-07.
Audience: designers and reviewers.
Evidence (local analysis, not evidence in the sense of ADR 0011): the structural audit on
`d046996a` (2026-12-07) and the `Bags` module-system pilot `E-MOD1` (unmerged local change
`uwovltuu` on `adr-0035-slices-3-4-judge`, archived in
[REPORT.md](../../experiments/bags-module-pilot/REPORT.md) and
[FRICTION.md](../../experiments/bags-module-pilot/FRICTION.md) with raw outputs under
`experiments/bags-module-pilot/raw/`).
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

The Lean packages of this repository hold 1,896 `.lean` files (`96,547` `scc` code lines), plus 364
Lean test files (`24,203` code lines). Two rules produced this layout: a limit of 200 physical
lines per file (`AGENTS.md`, `review-checklist.md` R12) together with mandatory Verso plain-words
docstrings (`37.3%` of physical lines), and the reorganization of 2026-11-10 into 7 organizational
divisions and 28 teams.

The result has four measured costs today:

1. **Micro-files and split clones.** The median file in `packages/belay-sqlite-model` has 46 code
   lines and 4 declarations (`35.3%` of files declare at most 2 non-example items). Inside the
   model package, 286 distinct non-generic file names appear in 2 to 5 team folders, covering 611
   files (`41.2%` of the package). Structural header lines (`import`, `namespace`, `end`, `open`,
   `set_option`, `variable`) consume `10,918` code lines (`11.3%` of `packages/`).
2. **Broken division order and cross-folder edits.** Upward imports across divisions (`21` from
   `Queries` to `Schema/Dispatch`, `5` from `Queries` to `Resolution`, `3` from `Schema` and
   `Programs` to `Tooling/Counterexamples`) tie 18 of the 33 team directories (`19` of the `37`
   non-root subdirectories) in `belay-sqlite-model` into one cyclic strongly connected component;
   `Shared/*` forms a 5-directory cycle and `Values/DateTime` with `Values/Scalar` forms a 2-team
   cycle (`64.6%` team-directory / `63.0%` subdirectory propagation cost). Across the last 196 Lean
   commits, `59.2%` touch at least 2 team folders (`22.4%` touch at least 4) and `23.0%` edit the
   `83.8 KB` module list in `packages/belay-sqlite-model/lakefile.toml`.
3. **Wide internal exposure and slow proof-edit rebuilds.** In core model folders, `54%` to `96%`
   of internal files are imported directly from other folders (`24` of `37` by name in `Bags`).
   Editing one tactic step in `Bags/CanonicalLaws.lean` rebuilds `329` model modules (`346.3` CPU
   seconds).
4. **Examples inside the production libraries.** `packages/belay-sqlite-model` builds 238
   `*Examples.lean` files (`8,357` `scc` code lines, `16.0%` of its files) plus 2 shared fixture
   files (`65` code lines) in `Queries/Fixtures` as part of the library, and
   `packages/verifier-conformance` builds 7 `*Examples.lean` files (`135` code lines).

This ADR replaces the division-and-team directories with domain-concept directories in a checked
acyclic order, raises the `.lean` file limit to `350` `scc` code lines with merged namespace blocks,
moves `*Examples.lean` files and shared example fixtures out of the production libraries into a
Nix-cached test suite, gives each core model concept two narrow facades (`<Concept>` and
`<Concept>.Exec`), and adopts Lean 4.34.1's `module` system bottom-up across `belay-sqlite-model`
and `verifier-conformance`.

## Context

### 1. Measurements on the repository (`d046996a`)

| Measure | Value |
| --- | ---: |
| `.lean` files / `scc 3.7.0` code lines in `packages/belay-sqlite-model` | 1,483 / 76,708 |
| `.lean` files / code lines in `packages/belay` (`347` module and tool files + `lakefile.lean`) | 348 / 16,705 |
| `.lean` files / code lines in `packages/belay-sqlite-text` (including `lakefile.lean`) | 33 / 1,945 |
| `.lean` files / code lines in `packages/verifier-conformance` | 30 / 1,055 |
| `.lean` files / code lines in `packages/public-doc-tools` | 2 / 134 |
| **Total `.lean` files / code lines in `packages/`** | **1,896 / 96,547** |
| Structural lines (`import`, `namespace`, `end`, `open`, `set_option`, `variable`) in `packages/` | 10,918 (`11.3%`) |
| Comment and blank lines in `packages/` (`154,086` physical lines) | 57,539 (`37.3%`) |
| Duplicate file names split across `≥ 2` folders in `belay-sqlite-model` | 286 names (611 files) |
| `*Examples.lean` files / code lines in `belay-sqlite-model` (+ `2` `Queries/Fixtures` files) | 238 / 8,357 (+ 2 / 65) |
| `*Examples.lean` files / code lines in `verifier-conformance` | 7 / 135 |
| Directories defining `Query.*` / `Database.*` / `Statement.*` / `Catalog.*` | 11 / 15 / 15 / 10 |
| Directories opening flat `namespace Belay.Sqlite.Model` in `belay-sqlite-model` (all packages + tests) | 28 (32) |
| Ad-hoc `roots` in `packages/belay-sqlite-model/lakefile.toml` | 34 |
| Direct imports in `Belay/Sqlite/Model.lean` | 181 |

Core SQLite concepts are split between an anemic `Shared/` data division (`69` files holding types
used by more than one division) and multiple operational divisions. For example, `SqlAdvance.lean`
(`143` physical lines in total: `61`, `32`, and `50`) is divided across
`Shared/Execution/SqlAdvance.lean`, `Schema/Dispatch/SqlAdvance.lean` and
`Programs/Scripts/SqlAdvance.lean`, all in `namespace Belay.Sqlite.Model`. Recursive subquery
evaluation lives in `Schema/Dispatch` while query evaluation and bag-step proofs live in
`Queries/Evaluation` and `Queries/Steps`; those two areas co-changed in `37` of the last `196` Lean
commits (`0.73` confidence) and account for all 21 upward imports from `Queries` into `Schema`.

Existing 2026-11-10 team directories also mix dependency strata internally and therefore cannot map
whole-directory-by-directory into an acyclic order: value operator and function tags (`Operators`,
`ScalarFunction`, `DateFunction`, `JsonFunction`) and `Value.compare` / `RowOrder` sit inside
`Shared/Resolved` and `Shared/Execution`; `CatalogTable` `CHECK` and generated-column definitions
(`Shared/Catalog/Checks`) store `Resolved.Expr` (`Shared/Resolved/ResolvedExprForm`);
`Queries/Evaluation` holds resolver files (`InsertCells`, `ResolveCallsBelow`) while
`Queries/Preparation` holds query-calm laws (`CountSelectResolution`, `SelectColumnResolution`);
`Schema/Columns` and `Schema/Rows` combine base table/row predicates with `ALTER TABLE ADD COLUMN`,
`PRAGMA integrity_check`, `PRAGMA foreign_key_check`, and script-frame laws; and
`Frontend/Codecs/Codec` imports `Lean`, `Shared/Resolved/Context`, and
`Shared/Execution/SqlExecution`.

Five files in `packages/belay-sqlite-model` outside the structural closure of
`tests/test_model_ownership.py` import `Lean` modules: `Frontend/Codecs/Codec.lean`,
`Frontend/Codecs/StatementAttr.lean`, `Frontend/Codecs/TracedAttr.lean`,
`Values/Json/Resolution.lean` (for `Belay.Sqlite.Model.Codec`), and
`Programs/Scripts/StepRuleAttr.lean` (`register_simp_attr step_rule`). Every other file of the
model package imports only `Belay.Sqlite.Model.*` and `Init`.

### 2. Findings from the `E-MOD1` pilot (`uwovltuu`)

Experiment `E-MOD1` consolidated `Belay/Sqlite/Model/Bags` (`37` implementation files and `1`
example file, `2,541` code lines including the `Bags.lean` facade) under Lean `v4.34.1`'s `module`
system at a `220`-code-line cap, moved `BagExamples.lean` to `tests/model/Bags/BagExamples.lean`,
and migrated all 33 external importers across `belay-sqlite-model` and `verifier-conformance`:

| Pilot measurement (`E-MOD1`, Run 2) | Before | After |
| --- | ---: | ---: |
| `Bags` files in `belay-sqlite-model` (excluding `BagExamples`) | 37 | 14 |
| `Bags` code lines (`scc`), like for like (`2,441 + 76` moved in → `2,378`) | 2,517 | 2,378 (`−139`, `−5.7%`) |
| Structural lines in `Bags` (`namespace`, `variable`, `import`, `section`) | 295 | 157 (`−46.8%`) |
| Non-facade `Bags` modules imported from outside `Bags` | 24 of 37 (`65%`) | 1 of 13 (`Bags.Exec`) |
| Exported `.olean` bytes of `Bags` | 8,109,424 | 1,458,040 (`18%`; `+ 5.45 MB` `.olean.private`) |
| `Bags` modules in `Classify` closure (`VerifierConformance.Tooling.Conformance.Classify`) | 20 (with laws) | 4 (`Exec`, `Defs`, `Choices`, `Eval`; 0 law files) |
| `Bags` public `.olean` bytes in `Classify` closure | 5,163,848 | 635,920 (`−88%`) |
| Corpus verdicts (`just dev-verdict`, 62 corpora) | 5,822 AGREE / 0 DISAGREE | 5,822 AGREE / 0 DISAGREE |
| Modules rebuilt in `Bags` (`module` importers) after 1 proof edit | 2 (36 replayed) | **1 (13 replayed)** |
| Total model modules rebuilt (plain external importers) after 1 proof edit | 329 (`346.3` CPU s) | 356 (`371.2` CPU s) |

Six technical rules emerged from `E-MOD1`:

1. **`220` code lines still forces cap-driven splits.** Declaration bodies in `Bags` occupy `2,216`
   code lines (`443` executable, `324` internal helpers, `1,449` laws). At `220` lines per file, 7
   of the 12 implementation files landed at `216` to `220` lines across 7 separate law files. A cap
   of `350` code lines allows natural sub-topic files (`8` to `9` files for `Bags` instead of `14`).
2. **Mechanical file concatenation loses lines; namespace merging saves `5.7%`.** Run 1 concatenated
   files without merging `namespace` and `variable` blocks and grew by `+145` lines. Run 2 opened
   each namespace once per file and deleted `139` lines in `Bags` (`162` lines total across all
   files), projecting `5,100` to `6,500` genuinely deleted code lines across `packages/`.
3. **Plain importers defeat `module` boundaries; `module`-to-`module` boundaries hold.** A plain
   (non-`module`) Lean file can reference `public` declarations of a privately imported internal
   module, can unfold non-exposed `public def` bodies, and is rebuilt by Lake after every proof edit
   below it. Converting a single concept to `module` while its importers remain plain increased
   rebuilds from `329` to `356` because law consumers imported one coarse facade. Conversely,
   between `module` files, editing a proof in either `CanonicalFormLaws.lean` or
   `Internal/Arrangements.lean` rebuilt `1` module and replayed `13`. Because a `module` file cannot
   import a plain file, `module` adoption in a package must proceed bottom-up across the whole
   package.
4. **`@[expose]` is required on executable definitions and instances.** Without `@[expose]`,
   `Bags/Defs.lean` fails compilation on the `Monad` instance of `ND` and `Quotient` operations, and
   `module` consumers fail `rfl`, `simp` unfolding, `decide +kernel`, and Verso `{assert}` blocks on
   operations in `Choices` and `Eval`. Exposed `Quotient.lift` definitions require their
   well-definedness helper lemmas (`Bag.perm_pairs`, `Bag.union_perm`) and decidability equivalence
   lemmas (`Bag.ofList_eq_iff`, `Ranked.permits_iff`) to live in the executable stratum with
   `public` visibility.
5. **Two repository tools required small updates for `module` files.** `PublicDocInventory` loads
   modules at `.private` level and reported `public` helpers of privately imported `Internal`
   modules as undocumented API until it tracked exported (`isExported`) import paths (`+38` lines
   across `PublicDocInventory.lean` and `tools/public_doc_*.py`, plus a single-pass module-index
   bucket fixing a 180 s timeout; `7,360 / 7,360` checks pass). `ProofCost` found `0` theorems in
   `module` files until its reader loaded `.olean`, `.olean.server`, and `.olean.private` (`+10`
   lines in `ProofCostModuleData.lean`). Direct heartbeat collection *inside* a `module` file is
   blocked while `Belay.Sqlite.Tooling.ProofCost.ProofCost` itself is a plain file.
6. **Lake rejects `Aux` as a final module name component** for cross-platform portability.

### 3. Triggered items from ADR 0016

Three items in the table "Deferred, with their triggers" of [ADR 0016](adr-0016-model-and-surface.md)
now have active triggers and owner approval (2026-12-07):

- **Curated public roots for the model** (`34` ad-hoc `roots` in `lakefile.toml` and `181` leaf
  imports in `Model.lean` edited on `13%` to `23%` of commits).
- **Examples out of the production library** (`238` `*Examples.lean` files in `belay-sqlite-model`).
- **Lean's `module` system (`private` by default, `@[expose]`)** (measured `329`-module rebuild
  cost on a single proof step, `54%`–`96%` internal file exposure, and `20` internal helper theorems
  in `Bags` alone removed from public documentation-inventory ceremony).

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

### D2. Concept directories in a checked acyclic order

The 7-division, 28-team directory layout of 2026-11-10 and the `Shared/` division are retired. Each
package organizes its directories by its own domain concepts. A declaration's target concept
directory is determined by the semantic stratum of the types and operations it defines and imports,
not by its 2026-11-10 team directory. A fast unit test (`tests/test_concept_dag.py`, deadline `< 5`
s) checks that directory-level imports form a strict directed acyclic graph (DAG) with zero cycles.

#### 1. `packages/belay-sqlite-model/Belay/Sqlite/Model/` (9 core concept directories + `Codec/`)

Listed from base to top; each directory imports only itself, `Init` (plus `Lean` only in
`Execution/StepRuleAttr` and `Codec/`), and directories strictly earlier in this partial order:

| # | Directory | Allowed model imports | Semantic stratum and contents |
| :-: | :--- | :--- | :--- |
| 1 | `Bags/` | none | `ND`, `Bag`, `Ranked`, choice and window enumerators, canonical forms, bag and ranked laws. |
| 2 | `Certificates/` | `Bags` | Choice combinators, certificate checks (`Certainty`), certificate laws (`CertaintyLaws`), search proposals. |
| 3 | `Values/` | `Bags` | `Value`, `Row`, `StoreValue`, `Affinity`, `Collation`, `Identifier`, operator/function/counter/profile enums (`Comparison`, `ArithmeticOperator`, `CompoundOperator`, `ScalarFunction`, `DateFunction`, `JsonFunction`, `TimeKeyword`, `CounterKind`, `ExecutionProfile`, `ReservedNames`), `Value.compare` and `RowOrder`, scalar arithmetic/comparison/truth/printf/pattern/UTF-8, `DateTime`, and `Json`/JSONB value operations (excluding `Expr`-level predicates and `Lean` codec instances). |
| 4 | `Syntax/` | `Values` | Unresolved SQL AST (`Syntax.*`, tokens, conflict algorithms, foreign-key actions, SQL rewrite edits) and the catalog-independent resolved expression and query forms (`Resolved.Expr`, `Resolved.Query`, `PragmaRows`, and structural predicates such as `ExprAny`, `ClockReads`, `StatementCounterReads`) stored inside `Catalog` `CHECK` constraints and generated columns. |
| 5 | `Catalog/` | `Values`, `Syntax` | `Catalog`, `CatalogTable`, indexes, views, triggers, `CheckConstraint`, `GeneratedColumn`, `Database`, `LiteralData`, column affinities and defaults, and pure data-level row/NOT NULL/unique/primary-key constraint predicates on `Catalog` and `Database` (excluding query-evaluating pragmas, DDL transitions, and execution frame laws). |
| 6 | `Resolution/` | `Catalog`, `Syntax`, `Values` | `Resolved.Statement`, `Context`, `Scope`, `PrepareError`, `ConflictPolicy`, `TriggerProgram`, and all name/scope/CTE/view/trigger/DDL/DML resolution functions and resolution-only specifications. |
| 7 | `Query/` | `Resolution`, `Catalog`, `Syntax`, `Values`, `Bags`, `Certificates` | Expression evaluation (`ExprEval`), faults and calm/quiet checks, aggregates and `sum` overflow, mutually recursive query-block, compound, window, and **subquery** evaluation and readiness (unifying query evaluation across `Queries/*` and `Schema/Dispatch`), read-only check pragmas (`integrity_check`, `foreign_key_check`) that evaluate queries over a database, and query-step finders under `Query/Finders/`. |
| 8 | `Mutation/` | `Query`, `Resolution`, `Catalog`, `Syntax`, `Values`, `Bags` | Write effects and foreign-key phases, `INSERT`, `UPSERT`, `INSERT … SELECT`, `UPDATE`, `DELETE`, `RETURNING`, foreign-key counters and actions, trigger execution, `CREATE`/`DROP`/`ALTER TABLE` (including `ADD COLUMN` backfill and generated-column writes), stored-SQL text rewrites, and their database-validity and key-uniqueness preservation laws. |
| 9 | `Execution/` | `Mutation`, `Query`, `Resolution`, `Catalog`, `Syntax`, `Values`, `Bags`, `Certificates` | `Connection`, `SqlState`, `Clock`, `Counters` state, `Outcome`, `Output`, single-statement dispatch (`statementRun`), multi-statement transitions (`advance`, `runSql`), `@[step_rule]` (`StepRuleAttr`, importing `Lean.Meta.Tactic.Simp.RegisterCommand`), `OutputPermits` / `runScriptPermits` claims, two-state and frame laws, and conformance laws. |
| 10 | `Codec/` | `Execution` and concepts below (plus `Lean`) | Separate Lake library target `Belay.Sqlite.Model.Codec` (not imported by `Belay.Sqlite.Model` or `Belay.Sqlite.Model.Exec`): `Lean.ToJson`/`FromJson`/`ToExpr` transport instances (`Codec`), `Json.Resolution`, `StatementAttr`, `TracedAttr`, and `ExecutionMessages`. |

Lean namespaces align with concept ownership (`Belay.Sqlite.Model.<Concept>`, or `Resolved` /
`Syntax` for those IR trees); core model types (`Value`, `Database`, `Catalog`, `Output`,
`Outcome`, `SqlState`) keep their root aliases exported from `Belay.Sqlite.Model` and
`Belay.Sqlite.Model.Exec` so user and surface proof terms stay concise.

#### 2. `packages/belay/Belay/Sqlite/` (6 user-surface concept directories)

Listed from base to top under `Belay/Sqlite/`:

1. `Syntax/` — compile-time SQL frontend (`sql`, `sql_file`, `sql_module`, `db!`, Verso `sql`
   documentation blocks and SQL commands).
2. `Program/` — `Script`, `Sql` monad and `LawfulMonad`, `Env` (clock and counters), `Run`,
   `Database.run`.
3. `Claims/` — `Holds`, `Empty`, `Fails`, `Succeeds`, `returnsResult`/`returnsBag`/`returnsLists`/
   `returnsRows`/`returnsError`, `Sql.Equiv`, `Migration.PreservesAt` and `Migration.CommutesOn`.
4. `Tactics/` — `sql_simp`, `sql_select`, `sql_listed`, `sql_run`, `sql_auto`, and phase rule
   attributes.
5. `Check/` — `#sql_check`, `sql_refute`, schema inference, compiled candidate screen, shrinker,
   counterexample formatting, and SQLite shell replay.
6. `ProofCost/` — standalone opt-in heartbeat collector and module-cost reader
   (`Belay.Sqlite.ProofCost`, not imported by `Belay`).

#### 3. `packages/verifier-conformance/`

After moving its `7` `*Examples.lean` files to `tests/model/Conformance/`, the remaining `23`
non-example files (`920` code lines) across 10 mirrored team folders collapse into one flat
directory `VerifierConformance/` (`Case`, `Classify`, `Native`, `Outputs`, `Predict`, `RunPass`,
`RunPassLaws`) plus `ConformanceRunner.lean`.

### D3. Model and conformance `*Examples.lean` files in a Nix-cached test suite

1. All `238` `*Examples.lean` files (`8,357` code lines) and shared test-only database fixtures
   (`Queries/Fixtures/*`, `2` files / `65` code lines, including `Schema/Dispatch/Examples.lean`
   among the `238`) in `packages/belay-sqlite-model` move to `tests/model/<Concept>/`, and the `7`
   `*Examples.lean` files (`135` code lines) in `packages/verifier-conformance` move to
   `tests/model/Conformance/`.
2. `tests/test_model_examples.py` compiles each file under `tests/model/` with the pinned compiler
   against the built `modelPackage` (and `conformance` for `tests/model/Conformance/`), with an
   explicit per-file subprocess timeout. By R15, its docstring states that it checks that the
   repository's moved model examples compile against the public roots `Belay.Sqlite.Model`,
   `Belay.Sqlite.Model.Finders`, and `VerifierConformance`.
3. By R20, `build-support/tests.nix` and `tests/nix_suites.json` run `tests/test_model_examples.py`
   in a dedicated cacheable Nix derivation (`modelExamples`) whose `fileset` inputs are limited to
   `common`, `tests/test_model_examples.py`, `tests/model`, `leanToolchain`, `modelPackage`, and
   `conformance`. Edits to `tests/model/` do not rebuild `modelPackage` or rerun conformance corpus
   suites, and edits to `packages/belay` do not rerun `modelExamples`.
4. Following `docs/development/lean-simplification-goal.md`, the lines moved from `packages/` to
   `tests/model/` are recorded as a **transfer** (zero line-reduction credit). Only net lines
   deleted across `packages/ + tests/` count toward the 45,000-line goal.

### D4. Two public facades per core model concept and a theorem-free `Model.Exec` root

1. Every core model concept `<C>` (`1` through `9` in D2.1) exposes at most two entrypoints to
   other concepts:
   - `Belay.Sqlite.Model.<C>.Exec` (`Defs`, `Choices`/`Eval` — operational types, decidable
     instances, and evaluators).
   - `Belay.Sqlite.Model.<C>` (`public import` of `<C>.Exec` and `<C>.*Laws`).
   No file outside `<C>/` may import `<C>/Defs`, `<C>/Eval`, `<C>/*Laws`, or `<C>/Internal/*`
   directly (except `<C>/Finders/*`, which `Belay.Sqlite.Model.Finders` imports).
   `tests/model_run_imports_test.py` enforces this narrow-facade rule across all packages and Lean
   tests.
2. **Classifier closure rule.** `Belay.Sqlite.Model.Exec` `public import`s `<C>.Exec` for the 9
   core concepts (excluding `Codec` and `Finders`). `VerifierConformance.Classify` imports
   `Belay.Sqlite.Model.Exec`. No module in the transitive import closure of
   `VerifierConformance.Classify` may declare a `theorem`, **except** a named allowlist of
   quotient-lift well-definedness and decidability-equivalence prerequisites directly referenced by
   an executable definition or `Decidable` instance in that same file (such as `Bag.perm_pairs`,
   `Bag.union_perm`, `Bag.ofList_eq_iff`, `Ranked.permits_iff`). Mixed files such as
   `Certificates.Certainty` split into executable decisions (`Exec`) and `*Laws` (`Laws`). When
   Slice 4 completes, `EARLIER_LAW_MODULES` in `tests/model_run_imports_test.py` is deleted (empty)
   and the theorem-free closure check covers the entire `Belay.Sqlite.Model` prefix, not just three
   subdirectories.
3. **Four Lake roots in `packages/belay-sqlite-model/lakefile.toml`.** The 34 ad-hoc `roots` of
   `Belay.Sqlite.Model` collapse to:
   - `Belay.Sqlite.Model` (`~10` `public import` lines: the 9 core concept facades),
   - `Belay.Sqlite.Model.Exec` (`~10` `public import` lines: the 9 executable concept facades),
   - `Belay.Sqlite.Model.Finders` (certificate searchers, carrying no law),
   plus the existing `Belay.Sqlite.Model.Codec` library target.

### D5. Bottom-up Lean `module` adoption in `belay-sqlite-model` and `verifier-conformance`

1. **Package scope.** Every `.lean` file in `packages/belay-sqlite-model` and
   `packages/verifier-conformance` starts with `module`. Because plain files can import `module`
   files and `E-MOD1` showed that `Belay.Sqlite.ProofCost` is currently a plain metaprogram,
   `packages/belay`, `packages/belay-sqlite-text`, and `tests/` remain plain files in this ADR.
2. **Exposure and visibility rules inside `module` files:**
   - Executable strata (`Defs`, `Choices`, `Eval`, and `Codec`) wrap exported types, instances, and
     computable functions in `@[expose] public section` so downstream `module` proofs can reduce
     them via `rfl`, `simp`, `decide +kernel`, and Verso `{assert}` blocks. Local non-prerequisite
     helpers stay outside `public section` (module-private).
   - Public law files (`*Laws.lean`) use plain `public section` (without `@[expose]`), keeping all
     theorem proof terms in `.olean.private` so proof-body edits replay downstream `module`s without
     recompiling them.
   - Auxiliary multi-file proof machinery lives under `<Concept>/Internal/*.lean` (never named
     `Aux.lean`). `<Concept>/*Laws.lean` imports `<Concept>/Internal/*` with plain private `import`
     (never `public import`), and `<Concept>.lean` never imports `Internal/*`.
3. **Tooling and structural test rules (validated in `E-MOD1`):**
   - `PublicDocInventory.lean` and `tools/public_doc_*.py` follow `isExported` import edges from
     each public entry root (`Belay.Sqlite.Model`, `Belay.Sqlite.Model.Finders`) and index constants
     by module index in a single pass; declarations in non-exported `Internal/*` modules and
     module-private declarations are excluded from public documentation requirements.
   - `ProofCost` reader (`ProofCostModuleData.lean`) loads `.olean`, `.olean.server`, and
     `.olean.private` when inspecting compiled `module` libraries.
   - `tests/test_model_ownership.py` parses `public`, `meta`, and `all` import modifiers and passes
     `-R <root>` to standalone `lean` invocations.
   - `tests/test_model_package.py` verifies both that `lakefile.toml` `globs` lists every source
     module of the package and that the `isExported` public closure of `Belay.Sqlite.Model` reaches
     every non-`Internal`, non-`Finder`, non-`Codec` facade and excludes every `*/Internal/*`
     module.

### D6. No compatibility shims and synchronized mutant anchors

By R4, replaced micro-files and old division paths are deleted in the slice that replaces them; no
re-export alias modules are left at old paths. Each slice updates `lakefile.toml`,
`conformance/*_mutants.py`, `conformance/coverage_catalog.py`, and affected documentation paths in
the same commit.

## Order

Implementation waits until ADR 0035 Slice 4 is merged so no active model branch conflicts with file
moves. Work then lands as five self-contained slices, each with its own task and status files in
`plans/` and passing all Nix suites and frozen corpus verdicts:

1. **Slice 1 — Guardrails, line-limit rule, and `module`-ready tooling.**
   Amend `review-checklist.md` R12 and `AGENTS.md` (D1); land the `E-MOD1` updates to
   `PublicDocInventory`, `ProofCostModuleData`, `test_model_ownership.py`,
   `model_finder_imports_test.py`, `model_run_imports_test.py`, and `test_model_package.py` (D5.3);
   add `tests/test_concept_dag.py` ratcheting current directory edges so no new cycle can enter.
2. **Slice 2 — Extract `*Examples.lean` and shared fixtures to `tests/model/` (D3).**
   Scripted move of the `238` model `*Examples.lean` files, `2` `Queries/Fixtures` files, and `7`
   conformance `*Examples.lean` files into `tests/model/` with the `modelExamples` Nix derivation in
   `build-support/tests.nix` and `tests/nix_suites.json`. Record the exact transferred `scc` line
   count in `docs/development/lean-simplification-goal.md`.
3. **Slice 3 — Bottom-up concept consolidation and `module` conversion of Foundation through
   Resolution (`Bags`, `Certificates`, `Values`, `Syntax`, `Catalog`, `Resolution`).**
   Convert concepts 1 to 6 in topological order (so every `module` imports only `Init`, `Lean`, or
   already-converted `module` concepts below it), placing declarations by semantic stratum (D2.1),
   merging split-clone files and namespace blocks (`≤ 350` code lines), and enforcing narrow
   `<Concept>` / `<Concept>.Exec` facades as each concept lands.
4. **Slice 4 — Bottom-up concept consolidation and `module` conversion of `Query`, `Mutation`,
   `Execution`, `Codec`, and `verifier-conformance`.**
   Unify recursive subquery evaluation inside `Query/`, convert directories 7 to 10 and
   `verifier-conformance` to `module`, collapse `lakefile.toml` `roots` to the four roots of D4.3,
   set `EARLIER_LAW_MODULES = frozenset()` in `tests/model_run_imports_test.py`, and flip
   `tests/test_concept_dag.py` to require **0** directory cycles. At the end of Slice 4, `100%` of
   `belay-sqlite-model` and `verifier-conformance` are `module` files.
5. **Slice 5 — Reorganize `packages/belay` into its 6 user-DSL concepts (D2.2).**
   Consolidate the `347` surface module and tool files (keeping `packages/belay/lakefile.lean` at
   the package root) into `Syntax`, `Program`, `Claims`, `Tactics`, `Check`, and `ProofCost`
   (`≤ 350` code lines, merged namespaces, plain files importing `Belay.Sqlite.Model` and
   `Belay.Sqlite.Model.Codec`), and align `tests/surface/` imports.

*Note on transient rebuilds during Slice 3:* While concepts 1–6 are `module` files and directories
7–10 are still plain files, editing a proof in concepts 1–6 rebuilds plain importers above them (as
measured in `E-MOD1`: `+8%` modules). Slice 4 completes the `module` graph across the entire model
and conformance packages, eliminating plain-importer rebuild cascades inside the model.

## Consequences

- **Comprehension and navigation.** `packages/` drops from `1,896` micro-files across mirrored
  org-chart trees to roughly `350`–`400` cohesive files across 9 core SQLite model concepts (plus
  `Codec/`) and 6 surface DSL concepts, with 0 duplicate split-clone filenames and 1:1
  concept-to-directory alignment.
- **Line reduction toward the 45,000-line goal.** Based on `E-MOD1`'s measured `46.8%` reduction in
  structural lines (`5.7%` of total code lines at a 220 cap, slightly higher at 350), consolidating
  headers and namespaces deletes approximately `5,500` to `6,500` `scc` code lines across
  `packages/` (~11%–13% of the remaining gap to 45,000), recorded separately from the `~8,500` lines
  transferred to `tests/model/`.
- **Capability effects.** Zero capability losses: all 30 capability groups (`S01–S17`, `M01–M13`)
  and all frozen corpus verdicts remain unchanged.
- **Localized changes and fast proof edits.** Breaking the 18-team, 5-team, and 2-team cycles into a
  strict 10-directory DAG and completing `module` adoption across `belay-sqlite-model` isolates
  proof edits to their defining module (`1` module rebuilt + `.olean` replay, versus `329` rebuilt
  modules / `346` CPU seconds today) and keeps `Internal/*` lemmas invisible to other concepts and
  to `PublicDocInventory`.
- **Leaner mutant and conformance builds.** `VerifierConformance.Classify` compiles only
  `Belay.Sqlite.Model.Exec` (zero metatheory law modules across the entire model, `~82%`–`88%`
  smaller public `.olean` files, and no `.olean.private` loading once `verifier-conformance` is
  `module`).
- **One-time churn in mutant anchors and Lake caches.** Moving and merging model files requires
  updating exact file paths in `conformance/*_mutants.py` and invalidates pre-move Lake caches once
  per slice.

## Alternatives considered

**Keep `< 200` physical lines, or cap at `220` `scc` code lines.** Rejected: `< 200` physical lines
penalizes Verso docstrings and created 1,896 ~40-line micro-files. `E-MOD1` tested `220` `scc` code
lines and showed that 7 of 12 files hit `216`–`220` lines across 7 separate law files; `350` lets
cohesion set file boundaries while keeping files under ~500 physical lines.

**Adopt `module` only in selected leaf concepts.** Rejected by `E-MOD1` evidence: plain importers
see through `module` boundaries and force Lake to rebuild across coarse facades (`329 → 356`
modules). Full bottom-up `module` adoption across `belay-sqlite-model` and `verifier-conformance` is
required to realize both encapsulation and proof-edit replay.

**Convert `packages/belay` and `packages/belay-sqlite-text` to `module` in this ADR.** Rejected
under R18: `Belay.Sqlite.ProofCost` is a plain command-elaboration metaprogram (`cannot import
non-module ProofCost from module`), the surface elaborators and C parser FFI use metaprogramming and
`@[extern]` linkage, and no downstream package in this repository builds on top of `packages/belay`
where `.olean` replay across packages is a measured bottleneck today. Plain surface files import
`module` model roots without friction.

**Merge files mechanically by script without merging namespace and `variable` blocks.** Rejected by
`E-MOD1` Run 1 evidence: mechanical concatenation increased `Bags` by `+145` code lines (`+2.6%`),
whereas namespace consolidation in Run 2 deleted `139` code lines (`−5.7%`).

## Not decided here

- Converting `packages/belay` (including `ProofCost` as a `meta` module) and
  `packages/belay-sqlite-text` to Lean's `module` system, if surface-internal proof-edit rebuild
  time or external user encapsulation later triggers it.
- Semantic or proof deduplication inside the consolidated concept files (separate simplification
  workstreams under `docs/development/lean-simplification-goal.md`).
- Fixes to the pre-existing `ParserLibrary.lean` `sql` token failure when running
  `PublicDocInventory` over the full `Belay` surface root (`E-MOD1` `REPORT.md` §2).
- A multi-engine `Belay` surface interface (remains governed by ADR 0016's second-engine trigger).

## Owner decisions

1. **Line-limit metric (D1):** Decided on 2026-12-07 to replace `< 200` physical lines for `.lean`
   files with an `scc` code-line cap (refined from `220` to `350` after `E-MOD1` measured 7 of 12
   files hitting `216`–`220`).
2. **Concept directories replacing divisions and teams (D2):** Decided on 2026-12-07 to retire the
   7-division / 28-team layout and `Shared/` in favor of domain-concept directories.
3. **Examples moved to `tests/model/` (D3):** Decided on 2026-12-07 to move `*Examples.lean` out of
   `packages/belay-sqlite-model` into `tests/model/`.
4. **Pilot-gated `module` adoption (D4, D5):** Decided on 2026-12-07 to run pilot `E-MOD1` on
   `Bags/` first and incorporate its findings into ADR 0036 before commencing any repository
   refactoring.
