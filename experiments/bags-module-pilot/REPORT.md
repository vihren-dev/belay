# E-MOD1: `Bags` as a deep module with the Lean 4.34.1 module system

Date: 2026-12-07. Audience: designers and reviewers of the planned ADR 0036.
Status: experiment complete; one local jj change on `adr-0035-slices-3-4-judge`, not pushed, not
for merge. All numbers are local runs on the development host and are not evidence in the sense
of ADR 0011. Task file: `plans/20261207-e-mod1-bags-module-pilot.task.md`.

Raw outputs: `raw/before/` and `raw/after/`. The static numbers come from `measure.py`, the build
times from `timing.sh`; both ran unchanged before and after. The implementation was written by a
Codex coder in two runs and reviewed by Claude Code, which also ran all before and after
measurements. The coder's log with exact error texts and diffs is [FRICTION.md](FRICTION.md).

## Result in short

1. **The file target cannot be met.** 2,441 code lines do not fit in 8 files of 220 lines. The
   smallest layout that keeps the three roles apart has 14 files.
2. **Consolidation saves 5.7% of the code lines of `Bags`,** all of it header and namespace
   lines. A mechanical merge saves nothing; the first run was 145 lines larger than the baseline.
3. **The `module` system gives no incremental build gain today, and the facade makes it slightly
   worse:** 329 modules rebuilt after one proof step before, 356 after. A plain (non-`module`)
   importer is rebuilt after every proof edit below it, and every other model file is plain.
4. **The module boundary works between `module` files.** Inside `Bags`, the same proof edit
   rebuilds 1 module and replays 13.
5. **The classifier boundary is a clear gain:** it reaches 4 `Bags` modules instead of 20, and no
   law.
6. **A plain importer sees through the boundary.** It can name each `public` declaration of a
   privately imported internal module. Only declarations without `public` are hidden from it.
7. **Two tools gave wrong results on `module` files without a change:** `PublicDocInventory` and
   the `ProofCost` reader.

## 1. Before and after

### Files and lines (`scc 3.7.0`, tracked `.lean` files)

| Scope | Files | Lines | Blank | Comment | Code |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Bags` with the facade, before | 38 | 4,369 | 526 | 1,302 | 2,541 |
| `Bags` without `BagExamples`, before | 37 | 4,209 | 489 | 1,279 | 2,441 |
| `BagExamples` in the model package, before | 1 | 160 | 37 | 23 | 100 |
| `Bags` with the two facades, after | 14 | 4,106 | 421 | 1,307 | 2,378 |
| `tests/model` (`BagExamples`), after | 1 | 149 | 37 | 23 | 89 |
| `packages/`, before | 1,896 | 154,086 | 17,634 | 39,905 | 96,547 |
| `packages/`, after | 1,872 | 153,724 | 17,520 | 39,884 | 96,320 |
| `tests/`, before | 364 | 38,459 | 5,304 | 8,952 | 24,203 |
| `tests/`, after | 365 | 38,608 | 5,341 | 8,975 | 24,292 |

The task text says that 36 of 37 files are imported from outside. Measured: the facade imports 36
of 37; **24 of 37 (65%)** are imported by name from a file outside `Bags`, by 33 files.

Where the code lines of `packages/` went (−227):

| Change | Code lines |
| --- | ---: |
| `BagExamples` moved to `tests/model` (transferred, not deleted) | −100 |
| `Bags` like for like: 2,441 + 76 moved in → 2,378 (**deleted boilerplate**) | −139 |
| Declarations of `Bags` theorems that moved in from `Queries/Steps` (transferred) | +76 in `Bags`, −76 outside |
| Header lines of the three `Queries/Steps` files that lost those theorems (deleted) | −10 |
| `Certificates.Certainty` split into decisions and `CertaintyLaws` | +7 |
| `PublicDocInventory.lean` (+12) and `ProofCostModuleData.lean` (+5) | +17 |
| Import lines of the importers, net | −2 |

In `tests/`, the 89 lines are the transferred examples; 11 import lines were deleted because the
examples now import the facade. Genuine deletion in all Lean code is therefore
139 + 10 + 11 + 2 = **162 lines**; 24 lines were added for the split and the tools.

Structural lines of `Bags` (nonblank lines that start with the keyword; `raw/after/structural-lines.txt`):

| Kind | Before (37 files) | Mechanical merge (15 files) | Final (14 files) |
| --- | ---: | ---: | ---: |
| `namespace`, `end NAME` | 140 | 178 | 52 |
| `variable` | 41 | 90 | 29 |
| imports, all forms | 78 | 50 | 32 |
| `set_option`, `open` | 36 | 13 | 12 |
| `module`, sections, bare `end` | 0 | 28 | 32 |
| **Total** | **295** | **359** | **157** |

The module system itself costs 32 lines in 14 files. Declarations are 2,216 lines (executable 443,
internal 324, laws 1,449), so 14 is the minimum: 3 + 2 + 7 files of at most 220 lines and the two
facades. Seven of the twelve implementation files are within 2 lines of the limit.

Final files (code lines): `Bags.lean` 9, `Exec` 3, `Defs` 119, `Choices` 189, `Eval` 174,
`Internal/Arrangements` 144, `Internal/Picks` 211, `ArrangementLaws` 219, `BagLaws` 218,
`CanonicalFormLaws` 219, `OrderingLaws` 218, `SelectionLaws` 220, `WindowLaws` 219,
`WindowListLaws` 216.

### Interface

| | Before | After |
| --- | ---: | ---: |
| Non-facade `Bags` modules imported by name from outside | 24 of 37 (65%) | 1 of 13 (`Bags.Exec`) |
| Importer files (model and conformance packages) | 33 | 36: 22 import `Bags`, 14 import `Bags.Exec` |
| Declarations with `public` in their defining module | all (no module system) | 273 |
| Of these, exported by the facade `Bags` | — | 253 |
| `public` in `Bags/Internal` (not exported by the facade) | — | 20 |
| Declarations without `public` (module-private) | — | 3 |

Only 3 declarations are truly private. The helper lemmas of `Bags/Internal` must be `public`,
because the law files in other modules use them.

### Compiled files of `Bags` (bytes)

| Kind | Before, 38 modules | After, 14 modules |
| --- | ---: | ---: |
| `.olean` | 8,109,424 | 1,458,040 |
| `.olean.server` | — | 406,920 |
| `.olean.private` | — | 5,450,272 |
| `.ilean` | 535,622 | 489,155 |
| `.ir`, `.ir.sig` | — | 193,616 + 2,464 |
| `.c`, `.c.o.export`, `setup.json` | 635,182 | 521,434 |
| **Total** | **9,280,228** | **8,521,901** |

The exported `.olean` is 18% of the old size. A plain importer sees every `public` declaration
and can unfold bodies that are not exposed, so it uses the private part too; the smaller file
only helps a `module` importer. This last sentence is concluded from the visibility probe, not
from a measurement of load time.

### Classifier (`VerifierConformance.Tooling.Conformance.Classify`)

| | Before | After |
| --- | ---: | ---: |
| First-party modules in the import closure (+2 toolchain modules named in headers) | 426 | 410 |
| `Bags` modules in the closure | 20 of 38 | 4 of 14 (`Exec`, `Defs`, `Choices`, `Eval`) |
| `.olean` bytes of those `Bags` modules | 5,163,848 | 635,920 (+ 816,640 `.olean.private`, 152,512 `.olean.server`) |
| Clean build of `Bags`: wall / CPU seconds, modules | 5.2 / 19.8, 37 | 5.9 / 12.6, 14 |
| Clean build of the classifier: wall / CPU seconds, modules | 67.1 / 312.1, 426 | 70.0 / 307.1, 410 |

Wall times were taken with other work on the 8-core host (load 3 to 10); CPU seconds are the more
stable figure. The clean classifier build is unchanged within noise (−1.6% CPU).
`just dev-verdict` over all 62 corpora: 5,822 AGREE, 2,104 MODEL_UNSUPPORTED, 0 DISAGREE, the same
as the baseline.

### One more proof step, then `lake build Belay.Sqlite.Model`

The edit adds `have _emod1 : True := trivial` to the first tactic proof of the file.

| Edited file | Modules rebuilt | of them in `Bags` | Wall s | CPU s |
| --- | ---: | ---: | ---: | ---: |
| Before: `Bags/CanonicalLaws.lean` | 329 | 2 (36 replayed) | 61.1 | 346.3 |
| After: `Bags/CanonicalFormLaws.lean` (law file) | 356 | 1 (13 replayed) | 72.4 | 371.2 |
| After: `Bags/Internal/Arrangements.lean` | 356 | 1 (13 replayed) | 68.9 | 370.0 |

Two effects are visible. Between `module` files the boundary holds: no other `Bags` module is
rebuilt, not even the law files that import the edited internal file. Outside `Bags`, all 355
plain modules that reach the facade `Bags` are rebuilt. The number is higher than before because
a law consumer now depends on every law file, where it earlier imported, for example, only
`Bags.CanonicalLaws`.

## 2. Technical findings and friction

### Visibility and rebuild rules of Lean 4.34.1 (probe in `probe/`)

| Importer of the facade | names a `public theorem` of a privately imported module | unfolds a `public def` that is not exposed | names a declaration without `public` | rebuilt after a proof edit below |
| --- | --- | --- | --- | --- |
| plain file | yes | yes | no | yes |
| `module` file | no | no | no | no (replayed) |

- A `module` file cannot import a plain file: `cannot import non-`module` ... from `module``.
  Adoption must therefore go bottom-up. `Bags` imports only `Init`, so it could go first. Of the
  1,445 other model modules, 963 reach `Bags`, only 1 (`Certificates.Certainty`) has all its
  first-party imports in `Bags`, and the longest import chain has 84 modules.
- The negative test of `tests/test_model_examples.py` holds exactly this table: the private
  theorem `Ranked.arrangeGroups_nil` is rejected for both importers; the internal public theorem
  `Bag.foldl_keepFirst` is rejected only for a `module` importer.
- Lake rejects a module whose last name part is `Aux` ("not portable").

### `@[expose]`

- **Mandatory in `Defs`.** With a plain `public section`, `Defs` does not compile:
  `Compilation failed, locally inferred compilation type differs from type that would be inferred
  in other modules` (the monad instance of `ND`); with an opaque `Bag`, the quotient operations,
  the eliminator and the equality decisions fail too.
- **Mandatory for `module` importers, optional for plain importers, in `Choices` and `Eval`.**
  Without it the files compile, and a plain importer passes every check. A `module` importer then
  fails `rfl`, `simp` unfolding (`Invalid simp theorem ... Expected a definition with an exposed
  body`), `decide +kernel`, Verso `{assert}` and checked `lean` blocks on `Ranked.windowLists` and
  `permutationsOf`. `#guard` works without exposure but needs `public meta import`.
- **Quotient proofs become public.** An exposed definition that uses `Quotient.lift` carries its
  well-definedness proof, so `Bag.perm_pairs` and `Bag.union_perm` had to change from `private` to
  public (`Unknown identifier ... A private declaration exists but would need to be public`). Six
  declarations changed visibility in total; no name, statement, docstring or proof body changed
  (`raw/after/preservation.txt`: 276 elaborated types match).
- `scoped` instances, `deriving`, `@[elab_as_elim]`, `@[simp]` and `grind` attributes worked
  across the boundary without a change. A checked `{name}` reference to a module-private theorem
  resolves inside its file. Closing a section needed `set_option doc.verso true` again in one
  probe.

### Laws that executable code needs

Some audited theorems (`Bag.ofList_eq_iff`, `Ranked.permits_iff`) are needed to define quotient
operations and decisions, so they stay in the executable files; "no theorem in `Eval`" cannot
hold strictly. `Certificates.Certainty` had to be split, because its proofs use bag laws and the
classifier imports its decisions. Five theorems in the namespace `Bags` were defined in
`Queries/Steps` and are in the axiom audit, so they moved into the law files.

### `PublicDocInventory`

`importModules #[{ module := entry }]` loads at level `.private` by default. For a `module` tree
with a privately imported internal module, `env.header.moduleNames` lists the internal module and
`env.constants` has its public constants and the mangled private names of both files
(`isPrivateName` is true for these). So the unchanged tool reported the internal public
declaration as an undocumented public declaration. At `.server`, the internal module is listed
without data and only exported constants are present; at `.exported`, docstrings are not found.

Diff: `PublicDocInventory.lean` (22 changed lines) follows the `isExported` import edges from the
entry and writes `"exported"` for each module; `tools/public_doc_coverage.py` (11 lines) excludes
constants of a module that is not exported with the reason "module is private to the entry
point"; `tools/public_doc_inventory.py` (5 lines) prefers the exported record when two entries
reach one module. A new test covers `public section`, `@[expose] public section`, private helpers
and the private import, in both directions. The 20 public declarations of `Bags/Internal` are no
longer in the checked set; `just documentation-inventory` passes with 7,360 of 7,360.

A second, unrelated cost appeared: the scan of all constants once for each module exceeded the
180-second limit, and now groups constants by module in one pass.

The inventory of the whole surface entry `Belay` fails in the unchanged tool too
(`ParserLibrary.lean:21:36: unexpected token 'sql'`), so surface-wide coverage is not verified
by this experiment; the Nix gate covers the model and the finders.

### `ProofCost`

- The unchanged `readModuleCosts` found **0 theorems** in a compiled `module` file: declaration
  ranges are in `.olean.server` and theorem bodies in `.olean.private`. The reader now loads the
  three parts for a `module` file (`ProofCostModuleData.lean`, 10 lines) and has a new CLI test.
  `belay-sql-check --costs` on the compiled `Bags` then lists 206 theorems as unmeasured.
- Cost collection inside a `module` file is not possible today: the collector
  `Belay.Sqlite.Tooling.ProofCost.ProofCost` is a plain file and cannot be imported from a
  `module` file. This is not solved in the pilot.
- A `module` consumer needs `public import Belay.Sqlite.Model.Bags` for a public theorem about
  bags (`Bag.card ... is imported privately`).
- The proof-cost tests (31 cases), the surface permitted-results and select-rule tests and the
  conformance query tests pass; `decide +kernel` results in `tests/surface` did not change.

### Lake and Python tests

- `lakefile.toml`: 43 changed lines, only module names in the library globs (12 new `Bags`
  modules, `Certificates.CertaintyLaws`; the example and `ReaderChoices` removed). Lake needs no
  option for `module` files and writes `.olean.server`, `.olean.private`, `.ir`, `.ir.sig`.
- `tests/test_model_ownership.py`: the import pattern accepts `public`, `meta` and `all`;
  standalone `lean -o` needs `-R ROOT` (`input file must be contained in root directory`).
- `tests/model_finder_imports_test.py`: `header_imports` requires `isModule` and `isExported` and
  can follow exported edges only.
- `tests/model_run_imports_test.py`: `bag_import_problems` with a unit and a kernel test for the
  narrow-facade rule and the law-free classifier rule, over all packages and Lean test files.
- `tests/test_model_package.py`: a new test that the export closure of `Belay.Sqlite.Model` has
  the bag laws and no `Bags/Internal` module.
- `tests/model_bag_imports_test.py`: also checks the facade file; `tests/model_bag_axioms_test.py`
  needed no change.
- `build-support/tests.nix`, `tests/nix_suites.json`: `tests/model` and the new test file are in
  the model suite.
- Not a module-system change: `tests/sql_file_support.py` (+22) rewrites the Plausible entry of
  the manifest so that the proof-cost CLI tests run offline in the development layout. Review it
  separately before any reuse.

All nine structural test files pass in an independent rerun (41 cases); the coder's runs report
101 distinct passing cases in total.

## 3. Projection for all package files

Data: `packages/` has 1,896 files and 96,547 code lines (50.9 a file); 10,918 of them are
structural lines by the same rule as above (11.3%; imports 4,176, namespaces 3,962,
`set_option`/`open` 2,618). `Bags` had 66.0 code lines a file and 12.1% structural lines.

- **Lines.** `Bags` removed 138 of its 295 structural lines (46.8%), which is 5.7% of its code.
  The same ratio on 10,918 structural lines gives about **5,100 lines (5.3%)**; the like-for-like
  ratio of `Bags` gives 5,500 (5.7%). This is about 10% of the 51,500 lines between today and the
  45,000-line goal. The condition is a careful merge of namespace blocks; the mechanical merge
  added 2.6%.
- **Files.** `Bags` went from 37 to 12 implementation files of 198 code lines on average, plus 2
  facades. 96,547 lines at 198 a file are about 490 implementation files, plus two facade files
  for each concept directory: roughly **1,896 → 550 files (−70%)**. The line limit, not cohesion,
  set the file borders in `Bags` (seven files within 2 lines of 220), and this would repeat.
- **Incremental builds.** With `module` in one concept only: **no gain; +8% rebuilt modules** if
  consumers import one facade. With `module` in every file from the bottom up, the measured
  behavior between `module` files (1 rebuilt, 13 replayed) projects a proof edit to rebuild only
  its own file instead of 329 to 356 modules (about 350 CPU seconds). That projection rests on
  the 14 `Bags` modules and the probe, not on a converted model; the import chain of 84 modules
  and the plain `ProofCost` collector are the known obstacles.
- **Clean builds.** No measurable change (classifier −1.6% CPU with 16 fewer modules).

## Open points for ADR 0036

- The limit of 220 code lines forced 14 files; a limit near 350 would have allowed the 8 files of
  the hypothesis (2,216 declaration lines in 3 + 1 + 3 files plus facades need about 320 a file).
- The facade trades precise imports for a narrow interface. A split law facade for each consumer
  group would keep the rebuild count near the old one.
- The audit list and the classifier rule decide where a theorem can live; both pulled laws into
  executable files or into `Bags`.
- Per-commit review (`just review`) and the Nix test suites (`just test-full`) were not run on
  this experiment change.
