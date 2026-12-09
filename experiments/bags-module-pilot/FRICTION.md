# E-MOD1 implementation observations

## Exported quotient operations

The first build of `Defs.lean` reported:

```text
Defs.lean:111:66: Unknown identifier `perm_pairs`
Note: A private declaration `perm_pairs` (from the current module) exists but would need to be public to access here.
Defs.lean:397:77: Unknown identifier `union_perm`
Note: A private declaration `union_perm` (from the current module) exists but would need to be public to access here.
```

The exposed definitions of `Bag.product` and `Bag.flatMap` include their quotient well-definedness proofs. Giving the two proof constants public visibility compiled the original terms.

## Classifier and audit boundaries

`Certificates.window_of_certain` uses `Ranked.window_iff` in both directions. The classifier reached that file through `Queries.Evaluation.QueryResults`. The classifier now imports the three certificate decisions from `Certificates.Certainty` through both `QueryResults` and `CallCertain`. The proof consumers import `Certificates.CertaintyLaws`. The audit also named bag theorems defined in `Queries.Steps.WindowZero`, `ReaderChoices` and `MeaningOrderLaws`. Their original statements, proofs and declaration documentation moved into the bag laws.

## Inventory of a privately imported module

The original tool reported `internalApi` as an undocumented public definition. The default `importModules` level is `.private`. Its module list included both fixture files, and its constants included the internal public name and both mangled private names. `isPrivateName` was true for the last two. At that level even the entry has effective `isExported = false`. At `.server` the header still lists the internal module with `hasData = false`, and the constant map contains only the two public entry constants. The server extension finds their checked Verso documentation. At `.exported` the header omits the internal module, and the extension cannot find either docstring. See [the original JSON](raw/after/inventory-fixture-before.json) and [the level probe](raw/after/inventory-levels.txt).

The tool keeps the complete environment for private-name and source attribution. It follows the original public edges in reverse dependency order from each entry. A public path from any requested entry takes precedence when coverage merges overlapping results.

## Header and compiler artifacts

`lean --deps` prints one `.olean` path per import, including both implicit imports of Init. `lean --deps-json` distinguishes those entries by `isMeta`; its result includes `isModule` and each edge has `isExported`. The classifier check follows private edges too. The model package check separately follows the public paths.

## Proof-cost reader

On the compiled `BagLaws` file, the original `readModuleCosts` reported `records=0 authored theorems=0`. The exported part contained no declaration ranges. The server part contained ranges, but only the private part held the full theorem constants. The reader now loads the three ordered parts for a module and reads the private data. An uninstrumented theorem must still appear among the unmeasured theorems. See [the original reader output](raw/after/proof-cost-before.txt).

## Exposure and name lookup

The first-run observations below used separate compiler roots. Run 2 repeated the controls on the new layout. [Final control sources, diagnostics and exit codes](raw/after/expose-controls.txt)

- Removing the entire exposure section attribute from `Defs` prevented the module itself from building. Lean reported `Compilation failed, locally inferred compilation type differs from type that would be inferred in other modules` for the monad instance and named `ND`. With opaque `Bag`, the quotient, eliminator and equality decisions also failed. Neither importer can consume a newly built file in that configuration.
- With only `Bag.decEqBySample` made opaque, its defining module compiled in both layouts. The final declaration is in `Eval`. The module user's `rfl` failed with `The following definitions were not unfolded because their definition is not exposed: Bag.decEqBySample`. The same plain user succeeded. The section change in the first probe also needed to re-enable Verso after the first `end`; the failed attempt reported `Can't add Markdown-format module docs because there is already Verso-format content present.` [Single-definition probe](raw/after/single-exposure.txt)
- Both `Eval` and `Decision` compiled with plain `public section`. For a module importer, `Ranked.windowLists` and `permutationsOf` then failed the definitional equality, explicit `simp` unfolding, `decide +kernel`, Verso `{assert}` and the checked Lean block. One diagnostic was `Invalid simp theorem ‘Ranked.windowLists’: Expected a definition with an exposed body` (Lean quotes the name with backticks). The plain importer passed all those checks. Each exposed control passed. These checks identify concrete causes for exposure. They do not establish that each definition in the exposed sections requires it.
- `#guard` uses compiled evaluation. With `public meta import` it succeeded for the opaque enumerations as well. Without that import the module user reported `Invalid ‘meta’ definition … ‘Ranked.windowLists’ is not accessible here`; the plain user could evaluate it. A Verso Lean block also required its own `open Belay.Sqlite.Model.Bags`. [Initial diagnostics](raw/after/expose-probes.txt)
- The scoped instance fixture failed with `failed to synthesize Inhabited Row` before `open scoped Samples`. With the scope open, plain and module importers both used the instance, derived equality, the simp theorem and the grind theorem. A checked `{name}` in a public docstring resolved a module-private theorem inside its defining file. The bag sources retain the original `@[elab_as_elim]` induction theorem, anonymous instances and namespace variables. [Attribute probe](raw/after/attribute-probes.txt)
- The bare compiler accepted the source when its working directory contained the source and produced the companions automatically. Outside the source tree it reported `input file … must be contained in root directory`. The isolated model compilation passes the copy root explicitly. [Compiler output and artifact list](raw/after/bare-compiler.txt) [Header JSON](raw/after/dependency-headers.json) [Printed dependencies](raw/after/lean-deps.txt)

## Private declarations and the two facades

The inventory counts original source declaration binders, constructors and fields, including anonymous instances recognized by their keyword. It excludes generated constants. For the per-file count, it classifies each module as an entry in its own right. The private count selects excluded compiler-private constants with original binders. The facade count includes public declarations in the compiler's export closure. There are 273 public declarations in their defining modules, of which 253 are exported by `Bags`, and 3 module-private declarations. [Counts by file](raw/after/declarations.txt)

The two negative tests use `Ranked.arrangeGroups_nil`, a private theorem, and `Bag.foldl_keepFirst`, a public theorem of a privately imported helper module. A plain importer can name the latter. A module importer cannot. Both can name `Ranked.window_iff`. All original declaration docstrings and proof bodies survived the move. The preservation check lists the six visibility changes. [Source comparison](raw/after/preservation.txt)

## File limits and imports

Run 1 contained 2,586 `scc` code lines. Its two facades used 13 lines, executable implementations used 545, and laws and internal helpers used 2,028. The 15 files retained namespace wrappers from the original files. The second run below measures the effect of removing those wrappers.

For a second count, I extracted each original declaration block, matched the whole block in its final file, grouped the blocks by final role and ran `scc` on their concatenation. The result excludes every module header, namespace, section and variable command outside a declaration. The executable declarations alone take 443 lines, so two executable implementation files cannot work at 220 lines each. The corresponding internal and public law bodies take 324 and 1,449 lines before their module structure. [Body counts](raw/after/declaration-size-bounds.txt)

In run 1, `Eval` publicly imported `Decision`, which held the arrangement decisions and the proofs needed to lift grouping through a quotient. The laws import the internal files privately. Some audited lemmas are prerequisites of executable declarations, including `Bag.ofList_eq_iff` and `Ranked.permits_iff`. They stay with those prerequisites so the classifier can use the executable facade alone. The run 1 classifier reached four bag modules.

The first consumer build could not resolve `Bags.Ranked.flatten_tieGroups` or `Certificates.classesSingle_iff`. Law consumers now import the concept facade or the certificate laws directly. The negative visibility test initially expected “Unknown identifier”. Lean issued `error(lean.unknownIdentifier): Unknown constant` for the fully qualified name. The test now requires the actual diagnostic and the full name. [Build diagnostics](raw/after/dev-build-initial-errors.txt) [Test diagnostics](raw/after/initial-test-diagnostics.txt)

## Changes to Lake and test coverage

- The model lakefile selects the replacement module names. It includes the certificate laws, removes the vacated reader module, and drops the library entry for the example moved to the test suite. [Exact Lake diff](raw/after/lakefile.patch)
- The bag dependency test checks the facade and recursively checks the internal files. The axiom test needed no edit. The finder helper validates the compiler header and the export flag on each edge. The run tests check direct shortcuts and the transitive classifier closure. Both the certificate and run unit fixtures use the current law module name. [Exact diffs](raw/after/tools-and-tests.patch)
- The ownership test follows public and meta imports and supplies the source root to the bare compiler. The model package test keeps its original full-closure checks and checks the public closure separately. The cross-package test checks the bag boundary against all package sources and Lean test fixtures. [Exact diffs](raw/after/tools-and-tests.patch)
- The example test builds each moved source and exercises both types of importer. The model Nix suite includes its source directory and Python file. The proof-cost CLI test compiles a consumer with one public theorem about bags and one private theorem. It checks both names in the report. [Exact diffs](raw/after/tools-and-tests.patch)
- The documentation fixture checks the exposed and plain public sections, their private helpers, the privately imported module, and the change to coverage when a second entry exports an undocumented internal declaration. The coverage merger handles shared modules reached from multiple entries. [Exact inventory and test diffs](raw/after/inventory.patch) [Fixture metadata](raw/after/inventory-fixture-after.json) [Fixture coverage](raw/after/inventory-fixture-coverage.json)

## Real documentation entries

The Nix target `just documentation-inventory` reads `Belay.Sqlite.Model` and `Belay.Sqlite.Model.Finders`. The result was 7,360 checked out of 7,360 authored, with zero missing, ordinary or unclassified declarations. [Nix output](raw/after/documentation-inventory.txt)

I separately passed the full surface entry `Belay` to the metadata extractor with the surface syntax libraries loaded. Both the original and modified extractor stopped at the same source location with `ParserLibrary.lean:21:36: error: unexpected token 'sql'; expected '_' or identifier`. The source parser uses the entry environment for each dependency. A focused check also found that the syntax declarations `dbBangTerm` and `sqlBangTerm` have checked docs, but their binders have no recognized source declarator. The pilot leaves the independent full-surface inventory incomplete. [Original extractor](raw/after/surface-inventory-before.txt) [Modified extractor](raw/after/surface-inventory.txt) [Focused diagnostics](raw/after/surface-coverage-focus.txt)

## Costs of the compiled bags

The run 1 reader found 49 authored theorems in `BagLaws`. Run 2 found 50 after the declaration moves. For the complete bag tree, I selected the actual model sources and compiled artifacts with a temporary Lake library whose roots and globs cover the bag facade and its descendants. I ran `lake env belay-sql-check --costs --library Bags --json` using the executable from the surface build. It reported 206 unmeasured theorems, zero measurements and zero stale records. The library was compiled with cost collection off. Running the binary directly outside `lake env` gave `error: cannot find the Lake installation`. [Reader output](raw/after/proof-cost-after.txt) [CLI JSON](raw/after/bags-cli.json) [Counts and diagnostic](raw/after/bags-cli-log.txt)

Turning collection on inside a module file also needs the collector import. A module with a public bag theorem and `import Belay.Sqlite.Tooling.ProofCost.ProofCost` failed at its header with the following diagnostic.

```text
cannot import non-`module` Belay.Sqlite.Tooling.ProofCost.ProofCost from `module`
```

The collector itself is a plain Lean file. The corrected report reads compiled module files without requiring that import. [Compiler output](raw/after/collected-module.txt)

## Building the CLI consumer fixtures

The surface tests construct an offline Lake package. With the development manifest, Lake tried to clone the already built Plausible dependency. The test process reported `could not execute external process 'git'`. I reproduced the failure with the original manifest and checked that a path entry for the same checkout resolves all dependencies. The fixture mirror now uses the built checkout for this entry. The Nix manifest already has a path entry. Both layouts use the same test assertions. [Manifest probe](raw/after/consumer-layout.txt) [Fixture diff](raw/after/tools-and-tests.patch)

The public theorem of the module fixture first used a plain import of the facade. Lean rejected the declaration’s signature. The message said that `Bag.card` “exists but is imported privately”. The fixture now uses `public import Belay.Sqlite.Model.Bags`. A private import still suffices for a private proof whose signature or body uses the name. [Consumer diagnostics](raw/after/proof-cost-cli-tests.txt)

The final workspace-root run passed all seven CLI tests. The other proof-cost test files passed their automatic collection, explicit collection, comparison, compatibility and layer checks. The surface permitted-results and select-rule tests passed, including their kernel decisions and axiom checks. The conformance permitted-results and query tests also passed. [CLI run](raw/after/proof-cost-cli-dev-root.txt) [Counts for each test file](raw/after/pytest-counts.txt)

## Inventory timeout on the complete model

During final verification the original per-module scan of the constant map exceeded the metadata query’s 180-second deadline. For each module, it traversed every compiler constant and selected the ones with that module index. The extractor now indexes the same constants by their compiler-assigned module index once. It uses the original order in each index bucket and the same metadata function. The unchanged Nix gate passed. In run 1, the entire inventory JSON for all 1,217 modules matched the earlier successful run, including every exclusion. [Timeout](raw/after/inventory-timeout.txt) [Report comparison](raw/after/inventory-comparison.txt) [Exact diff](raw/after/inventory.patch)

## Run 2. Namespace and binder consolidation

The final tree has 14 files and 2,378 `scc` code lines. It saves 208 lines against run 1 and 63 lines against the 37-file baseline, while retaining the 76 lines of declarations from `Queries/Steps`. The table counts matching source lines with the example file excluded and both final facades included. The last row includes the exposed public sections and the three pairs of anonymous `section` and `end` commands. [Matched prefixes and counts](raw/after/structural-lines.txt) [Per-file scc output](raw/after/scc-files.txt)

| Structural lines | Before (37 files) | Run 1 (15 files) | Run 2 (14 files) |
| --- | ---: | ---: | ---: |
| `namespace` and named `end` | 140 | 178 | 52 |
| `variable` | 41 | 90 | 29 |
| Imports, including `public import` | 78 | 50 | 32 |
| `set_option` and `open` | 36 | 13 | 12 |
| `module`, sections and bare `end` | 0 | 28 | 32 |

The 101 executable declaration bodies occupy 443 lines, the 21 internal helper bodies occupy 324, and the 150 law bodies occupy 1,449. At 220 lines per file, the bodies alone require three executable files, two internal files and seven law files. The two required import-only facades bring the minimum to 14. The final tree attains each bound and its largest file uses 220 lines. [Body counts](raw/after/declaration-size-bounds.txt) [Totals by role](raw/after/role-totals.txt)

Each namespace opens once per file. `Eval` keeps the parent bag namespace open across its two child namespaces. Its sort and `SortOrder` precede `Bag.sample` and `Ranked.rankLists`. The SQLite limit adapters follow `Ranked.window` because their module introduction has a checked reference to it. `WindowLaws` places `length_slice` and `Bag.take_bind_arrange` before the single `Ranked` block that uses them.

Three short sections limit instance arguments within a single namespace. In `Eval` and `Internal/Arrangements`, the arrangement operations with `[BEq α]` use the caller's Boolean equality. The canonical-form declarations use the equality from `[DecidableEq α]`. In `CanonicalFormLaws`, `arrange_canon` and `canon_canonical` need a section instance before `arrange_eq_iff_canon`, which declares its own instance. Keeping the sections separate preserves the original binders and instance terms. All 276 elaborated types from run 1 matched, including private declarations, anonymous instances and structure fields. A separate comparison with the pre-pilot types found one generated matcher with a different name. Its type and definition matched. Every complete declaration and all 37 module docstrings matched the run 1 text. [Preservation results](raw/after/preservation.txt)

An attempted placement of `Ranked.mem_of_mem_tieGroups` produced “Unknown identifier `flatten_tieGroups`” in `Internal/Picks.lean`. Its proof and its checked docstring both use that theorem. The concatenation law now lives in `ArrangementLaws`, before the internal membership proof. `OrderingLaws` imports the helper privately for `tieGroups_sorted_apart`.

The model Lake library now selects `Choices` and the seven law files. `Choices` contains the universal arrangement decisions and the selection operations. `Defs` contains the ranked arrangement decision and `Eval` contains sorting and sampling. The public source map now links to `Eval` for `stableSort_perm`. The classifier test requires all four executable modules by name. Its compiler header walk found exactly those four, with zero boundary violations. [Lake changes](raw/after/lakefile.patch) [Test changes](raw/after/tools-and-tests.patch) [Compiler header walk](raw/after/facade-imports.txt)

The exposure controls were repeated on copies of the final `Defs`, `Choices` and `Eval` sources. With exposure enabled, each compiled and both importer modes passed. Removing exposure from `Defs` again prevented the module from compiling. With exposure removed from `Choices` or `Eval`, the plain importer passed and the module importer failed the definitional checks on `permutationsOf` or `Ranked.windowLists`. [Final exposure controls](raw/after/expose-controls.txt)

The final Nix inventory checked the same 7,360 public names as run 1, across 1,216 modules. Its 28,252 exclusions include compiler-generated declarations. The public-name comparison therefore uses the inventoried declaration names and their checked documentation status. [Nix result](raw/after/documentation-inventory.txt) [Inventory comparison](raw/after/inventory-comparison.txt)
