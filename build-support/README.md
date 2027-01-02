# Immutable project builds

Run `nix-build build-support/default.nix -A conformance --no-out-link` with Nix's
`flakes` experimental feature enabled (`builtins.fetchTree` needs it). This is an
ordinary Nix expression. The flake in `nix/flake.nix` also exposes the same test
derivations as `checks.<system>`. The development shell remains
`nix develop path:./nix`, with the existing `nix/flake.lock` pin.

Targets `leanToolchain`, `parserLibrary` and `conformance` share the locked
nixpkgs input. Derivations build offline after their declared archives/packages
are fetched. Lean is exactly 4.36.0; neither Elan nor a nixpkgs Lean version is
used. Linux binaries use the pinned loader via autoPatchelf. Darwin upstream
binaries already use bundled-relative/platform loaders.

`docGen4` builds the exact doc-gen4 v4.36.0 manifest closure.
`apiReferenceCore` builds the doc-gen4 database for Lean's `Init` and `Std`
from the toolchain and doc-gen4 only. `apiReferenceBase` adds the public Lean
library to a copy of it and writes the HTML reference, with a placeholder in
its source links, so it does not change with the commit.
`apiReference` copies it and puts the required `referenceRevision` full commit
hash into the source links. `just reference HASH`
runs it in a sandbox and links the output at `build/api-reference`. These
targets are separate from `conformance` and its closure. See the
[API reference guide](../docs/development/api-reference.md).

`theoremDependencies` reads the compiled core, SQLite domain, preparation,
model, codec, text, surface and
conformance libraries. `just theorem-dependencies` writes an offline HTML
browser and JSON graph at `build/theorem-dependencies`. The
[dependency guide](../docs/development/theorem-dependencies.md) explains coverage, helper
paths and optional existing proof costs. `tests.theoremDependencies` checks
the exporter and report against compiled fixtures.

Reference generation redirects links to omitted recursors on Belay pages
to their parent types. See [ADR 0009](../docs/adr/adr-0009-cached-core-reference.md)
for the scope of this correction.

`parserLibrary` builds the in-process SQLite parser library, as
[ADR 0007](../docs/adr/adr-0007-parser-library.md) decides. Nix owns all parser
build reuse; there is no separate local builder or content-stamp cache. The
release derivations (`parserLibrary.releases`) fetch each release's archives by
the hashes of `parser/dialects.json` and run `parser/release_step.py`: it cuts the
tokenizer out of `sqlite3.c`, checks the cut with `parser/slice_check.py`,
transforms the grammar with `parser/generate.py` and computes the identities.
`parserLibrary.generated` writes the tree that is committed under
`parser/generated/`; `just parser-sources` runs the generation once, and no check
run generates again (ADR 0029). Nix compiles the committed files with Lean's
`clang` into `parserLibrary.library`. `parser/library_steps.py` writes the tree
and checks the library's exports. The test suite
`tests.parserLibrary` checks the library. Lake compiles the library's C code in the text package, so the translation
program of `conformance` contains the parser. See the [SQLite syntax boundary](../docs/development/sqlite-parser.md).

Each package below has a Lake configuration and its own derivation
(`lean-package.nix`). Nix builds the package once in a copy of the
repository layout that holds the outputs of its dependencies. Lake
replays those outputs and compiles only the package's own modules. The output
is the package's Lake workspace. `tests.packages` checks that a workspace that
requires an output compiles nothing. The packages are `corePackage`
(`packages/belay-core`), `domainPackage`
(`packages/belay-sqlite-domain`: shared SQLite values, syntax, catalog,
expressions, resolution and optional codecs), `foundationsPackage`
(Foundations v2), `relationalPackage` (Relational), `sqlitePackage`
(`packages/belay-sqlite`: statement preparation, execution and laws), `modelPackage`
(`packages/belay-sqlite-model`: `Belay.Sqlite.Model` and its codec),
`verifierConformance` (`packages/verifier-conformance`: the test-only conformance
library and runner), `docTools` (`packages/public-doc-tools`: the documentation
inventory), `textPackage` (`packages/belay-sqlite-text`: the parser library's binding and
the translation of SQL text to domain syntax) and `surfacePackage`
(`packages/belay`: the surface, which requires the text package).

For development, `lake build BelaySqlite` in `packages/belay-sqlite` fetches
[Relational](https://github.com/vihren-dev/belay/tree/1cf1ad162eed4ef49b0aa795ff3049a580f5e115/packages/belay-relational)
at the revision in the package's Lake manifest. Relational uses the sibling
Foundations package from that checkout. [sqlite.nix](sqlite.nix) verifies
both source trees together and points Lake at their installed outputs.
The installed engine can then replay its dependencies without Git or a network.
`tests.packages` checks `tests/sqlite/Cleanup.lean` with the permanent engine
and its dependencies. Only `tests.migration` compiles `tests/sqlite/Text.lean`,
`tests/sqlite/Comparison.lean` and the proofs in `packages/belay-sqlite-migration`
against both engines.

The text build uses only the domain package and the parser sources.
It can translate SQL before the model builds.
The harness sends SQL text to the text package's translation program
(`belay-sqlite-translate`) in `conformance`, which gives the model's statement syntax. The
conformance runner resolves statement syntax itself.
`just build` builds `conformance` at `build/conformance`; it does not rebuild Lean through
Elan or Lake outside Nix, and it writes nothing into the checkout's `packages/`. The test
recipes use `build/conformance` as their runtime root; set `SQLITE_VERIFIER_RUNTIME_ROOT` to
use another immutable runtime output. Reports remain in the checkout's `build/`, so the
runtime itself needs no mutable staging copy.

`just test-nix` runs `tests/test_source_identity.py`, which
checks each declared input through real Nix source identities. Each declared input relation and component-level
ignore rule is selectable; cases cover additions, edits, renames, deletions and
missing required inputs. CI runs
them for the `infrastructure` and `full` scopes. Fixtures contain tiny
synthetic inputs; they never copy a checkout or build a package.

Lean archive digests come from the official GitHub v4.36.0 release asset metadata.
Nix verifies each downloaded archive against its pinned digest. Native build
and loader checks must pass on both supported platforms;
evaluating Linux derivations on Darwin does not validate Linux execution.
The [upgrade status](../plans/20261006-lean-4-34-1-upgrade.status.md) records
the actual verification evidence.

`tests.model`, `tests.frozen`, `tests.harness`, `tests.sample`, `tests.upstream`,
`tests.corpora`, `tests.parserLibrary`, `tests.packages`, `tests.documentation`,
`tests.surface`, `tests.surfaceAssertions`, `tests.surfaceClaims`, `tests.surfaceChecks`,
`tests.surfaceSchemaChecks`, `tests.surfaceS6`, `tests.surfaceAutomation`, `tests.surfaceSelect` and `tests.surfaceProofCost` are independent pytest derivations declared in `tests.nix`. `tests/nix_suites.json` gives their test-file ownership and also
drives the host `--source-checks` exclusions. The model, coverage, frozen and
harness inputs are shared pytest support, pinned Python/pytest, their explicit
conformance helpers, the SQL frontend modules in `tests/conformance_frontend.json`,
parsers and pinned SQLite; only frozen adds the frozen corpora and retained reports.
Conformance targets exclude unrelated tests and documentation. Changes to shared
pytest support invalidate every suite. Nix owns all result reuse.
The sample owns the frozen v4 and synthetic inputs plus their shared replay and
validation helpers. Full-only historical evidence and tests do not invalidate it.
`developmentTests` selects every target except `tests.model` and the suites split from it
(`tests.columnDefaults`, `tests.schemaChanges`, `tests.queries`, `tests.coverageStatements`,
`tests.coverageFeatures`), `tests.frozen` and `tests.corpora`;
the full target set remains in CI.

`publicDocumentation` checks the compiled public import closure against its
source parser and original compiler references. Every authored public
declaration, constructor and field must have direct checked Verso documentation.
Missing, ordinary and unclassified documentation fail this development target.
`just test`, `just test-full` and reference generation run this gate. Its
inventory tool is the `docTools` package (`packages/public-doc-tools`) with the
Python driver `tools/public_doc_inventory.py`; neither is in the conformance
runtime. `tests.documentation` runs the inventory on small fixtures.

`conformanceRuntime` holds only the outputs of `verifierConformance`: the
`VerifierConformance` Lean library and the test-only `conformance-runner`.
`conformance` assembles its compiler, library and parser links. `tests.model` uses
this runtime, including native acquisition and the model-mutation checks.
Changes inside `packages/verifier-conformance/` invalidate only the conformance
package, not the model.
Use `just conformance-build`, then `python3 -m pytest tests/conformance_model_test.py
--runtime-root build/conformance`, to force a focused local run. `just conformance
--repeat 3 --prove` writes the prototype's JSON cases, proofs and timing report.
The native engine uses its default build configuration. The runner checks version,
source ID and MAX_COLUMN, then verifies library-default DQS_DML/DQS_DDL on every
connection. The shell fixture runner enables both to match the library profile.

Flake equivalence tests stage a temporary Git source boundary so the real Nix 2.18
subdirectory-flake command also works from a dedicated Jujutsu workspace without
a colocated `.git`. The project itself continues to use Jujutsu.

Run all checks of `tests` through the flake:

```sh
nix flake check ./nix -L \
  --option sandbox true --option sandbox-fallback false \
  --extra-experimental-features 'nix-command flakes'
```

Use `./nix` for checks: Nix includes the Git repository, allowing the subdirectory
flake to access project sources above it. `path:./nix` copies only that directory
and is suitable for the standalone development shell, not project checks.
`--no-build --all-systems` evaluates both platforms without running their tests.

`just test-pr` links the suites of `tests/nix_pr_suites.json` in
`build/nix-tests-pr`. CI supplies additional directly edited owners
through `BELAY_PR_EXTRA`, a JSON array of suite names.
`just test-nightly` links all regular suites except `surfaceProofCost`
in `build/nix-tests-nightly`. See [CI](../docs/development/ci.md)
for release and audit commands.

The installed Nix 2.18 cannot create result links from `flake check`, so `just test`
builds `developmentTestReports`, which links each suite of `developmentTests` under its
name in `build/nix-tests` (for example `build/nix-tests/harness/junit.xml`).
`just test-full` builds `testReports`, with all `tests` in `build/nix-tests-full`, and
`just test-scheduled` builds `scheduledTestReports` in `build/nix-tests-scheduled`;
CI keeps these folders.
`just test-cases tests/conformance_model_test.py` forces an ordinary
pytest run. The non-flake `nix-build -A tests.model` entrypoints remain available.
On a miss, the target runs pytest and saves `junit.xml` under its output.
On a hit, Nix reuses the successful output; no pytest process runs. Failed pytest executions fail the derivation.

Keep sandboxing enabled for these builds, including manual invocations. This is
explicit in the recipe and CI configuration because Nix defaults differ by OS.
Sandboxing blocks undeclared checkout inputs; it is not a guarantee against
nondeterminism from clocks or platform behavior. Nix daemon tests remain fresh host executions.

ADR 0004's optional `conformanceNative.fixture`, `conformanceNative.coverage`,
`conformanceCoverage`, and `conformanceDocs` derivations rebuild upstream mining,
source instrumentation, and release requirement evidence separately. They do not
alter the model. See [progress and coverage](../docs/records/conformance-progress.md).
Hypothesis is an input only to `tests.model` and the development shell.
