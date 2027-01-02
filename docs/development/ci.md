# Continuous integration

CI uses Nix to cache builds and expensive hermetic pytest suites. The earlier
[ADR 0001](../adr/adr-0001-pytest-and-nix-ci.md) unit-result receipts and coverage
aggregation have been superseded by [Nix test targets](../../build-support/README.md).

## Verification tiers

Linux checks pull requests and pushes to main. The required macOS job
reports the platform skip on these runs. The independent Verdict workflow
checks the locked claims on PRs, main pushes and version tags.

| Scope | Trigger | Commands |
| --- | --- | --- |
| `docs` | Only documentation or review records | Link and routing checks |
| `stack` | Intermediate PRs in a GitHub stack targeting main | Review log, links, routing tests and Python compilation |
| `test` | Ordinary PRs and main pushes | `just test-pr` |
| `infrastructure` | Build definitions and shared test helpers | `just test-full test-nix` |
| `nightly` | Linux schedule | `just test-nightly test-scheduled-checks` |
| `full` | Stack top, version tags, manual CI, judge, environment, parser, workflow and build entry point changes, or an empty diff | `just test-full test-nix test-scheduled-checks` |

`tests/ci_scope.py` compares the base and head without rename detection.
The PR baseline builds the runtime and documentation inventory and runs
source tests, package checks, documentation tests, sampled conformance,
parser tests, harness checks and surface assertions. CI adds regular
suites that own changed tests. Changes to proof cost, observability or
theorem dependency tools select their suites. Changes under
`packages/belay-sqlite-native/` or `tests/native-import/` and changes to
`build-support/native-import.nix` select `nativeImport`. Changes to the
`belay-sqlite`, `belay-sqlite-domain` or `belay-sqlite-migration` packages
or the `Comparison.lean` and `Text.lean` fixtures in `tests/sqlite` select
`migration` to compare with the reference.
Writer tests and Lake configuration changes request full verification.
Run the affected cases locally as well. A change to a Lean definition
alone does not select all suites that import it.

### GitHub pull request stacks

GitHub runs the workflows for each PR. The Linux Check job reads
[GitHub’s stack metadata](https://docs.github.com/en/pull-requests/how-tos/merge-and-close-pull-requests/optimizing-ci-for-stacked-pull-requests)
from the pull request event. A position below the stack size uses the
`stack` scope. It checks the append-only review log against the immediate
base, runs the documentation and routing checks, and uses Python 3.14
to compile the sources in `conformance`, `tests` and `tools`. This matches
the development shell's Python minor version. The runner's default Python
cannot parse the generic functions and type aliases used in the stack.
This job skips Nix setup, cache transfers and build artifacts. The separate Verdict job still
runs the locked judge on each PR, including intermediate positions
([ADR 0011](../adr/adr-0011-product-trust-and-development-integrity.md)).

The top position runs `full` on the combined checkout, even for a
one-PR stack or a documentation-only final diff. A non-null stack with
invalid metadata or another target branch also selects `full`. Absent
or null stack metadata keeps ordinary path selection. Naming a branch
after a stack has no effect.

Merge the stack together. A green intermediate Check does not establish
that the intermediate checkout passes the full suite. Before merging a
prefix separately, run the manual CI workflow on its final branch and
confirm it passed on the exact commit you intend to merge. Check the
reported scope again if the stack changes after the run.

### Nightly and release verification

The nightly run adds the other regular suites except `surfaceProofCost`.
It includes SELECT and frozen evidence. Run `just test-release` to reproduce
the full recipes and verdict locally. Push a version tag matching `v*`
for the release candidate. Before publishing, require successful Linux
and macOS checks and Verdict on that exact tagged commit. A manual CI run
also exercises both platforms. It does not publish a release or replace
the tag verdict.

Every scope checks the review log with `tools/review_log_check.py`. Each review
and each resolution is one file, `reviews/ID/review.json` or
`reviews/ID/resolution-N-SECOND.json`, so parallel branches never change the
same file. Each file must hold a valid record at the path that its record
determines, and each record file of the base commit must be present with the
same bytes. Other files under `reviews/` fail the check. The review statistics
use the date of a resolution to find its latest outcome.

Infrastructure, nightly and full runs build the
[checked API reference](api-reference.md). They use the
pinned Nix environment with the checkout's full commit hash for source links.
Only the last, cheap step uses that hash. The expensive base build does not, and
`tools/ci_store_gc.py` keeps it in the saved cache, so a run whose Lean sources
match the cache reuses it.
CI retains `api-reference-SYSTEM` for 14 days, including when a later check
fails. `just documentation-inventory` checks authored Verso coverage.
Documentation dependencies stay outside the conformance runtime.
The complete job has a 105-minute limit on Linux and a 120-minute limit on macOS:
without a saved Nix store, the macOS runner builds the Lean packages for about 60
minutes before the test suites start, and on Linux a change of the model took 66 to
74 minutes on 2026-12-07 and 2026-12-08 (#547). The reference phase has a 60-minute limit.
The phase that runs the scope's `just` recipes has a limit of 75 minutes on Linux and
100 minutes on macOS (`CHECKS_PHASE_LIMIT_SECONDS`). The scheduled mutant suites, which took more than 30 minutes
in that phase, run in the separate job `mutants` instead: one runner per suite, a 75-minute job
limit, and a suite limit of 2700 seconds. Individual compiler and suite deadlines remain
unchanged; a job that reaches its aggregate limit fails.

Each complete check invocation enters the pinned Nix environment once. `tools/ci_checks.py`
checks resources, builds the conformance runtime and
invokes the selected recipe.

`just test-full` builds independent Nix test targets, the suites of `tests`, through
`nix-build -A testReports`. Each suite's output, with its `junit.xml`, is at
`build/nix-tests-full/SUITE`. These are among them; the flake exposes the same
derivations as `checks.<system>`:

- `tests.model`: production SQL translation and concrete Lean model assertions,
  compared with pinned native SQLite on authored and generated cases.
- `tests.columnDefaults`, `tests.schemaChanges` and `tests.queries`: the column defaults
  of added columns, the other schema changes, and the queries with their syntax. They
  were part of `tests.model`, which took more than its 1200 s limit on hosted macOS.
  Each of the four suites should take at most half of the limit there.
- `tests.coverageStatements` and `tests.coverageFeatures`: the authored coverage cases
  (`tests/conformance_query_coverage_test.py` and `tests/conformance_feature_coverage_test.py`),
  each with a kernel proof of its verdict. They were part of `tests.model`, which took more
  than 1160 s on hosted macOS with them; the three suites now each take about a third of the
  former time.
- `tests.frozen`: replay and classification of the frozen corpora (v1 to v28)
  and checks of the retained evidence reports.
- `tests.corpora`: complete validation of each locked frozen corpus.
- `tests.harness`: fast acquisition, storage, profile and workload checks of the
  conformance harness.
- `tests.sample`: all frozen v4 authored and synthetic cases plus a stable
  upstream sample, with fresh native replay and model classification within
  120 seconds.
- `tests.upstream`: Tcl capture, sampling and import-fidelity checks.
- `tests.parserLibrary`: the in-process parser library: one process with all
  grammars, and, on Linux, the sanitizer job over every parser test input and
  corpus text. Its runtime root holds the built library and inputs, so a model,
  harness or documentation change reuses the result.
`just test-scheduled` builds the scheduled suites of `tests/nix_scheduled_suites.json`
with `nix-build -A scheduledTestReports` (outputs in `build/nix-tests-scheduled/SUITE`).
The nightly and full scopes run the writer checks with
`just test-scheduled-checks`. For an optional mutation audit select
`mutants` when dispatching CI manually. Only that choice starts the
Linux matrix, with one `just test-mutants SUITE` job per suite from
`tests/nix_mutant_suites.json`. Mutation reports are separate from
the release checks.

The `mutants` job reuses accepted results. It evaluates the Nix derivation of its suite
with `nix-instantiate` (about one second) and restores the report of an accepted run of
that derivation on the same platform from the GitHub Actions cache, under the key
`mutant-report-v1-SYSTEM-DERIVATION`. With a report, the job skips the store restore and
the run, and retains the restored JUnit report. Without one, it runs the suite, and a
passed manual audit on `main` saves the report (a few kilobytes) under that key. The
derivation covers every declared input of the suite, so a change of any input runs the
suite again. Other refs may read reports but cannot save them.

- `scheduledTests.writers`: round trips of the corpus writers of the authored cases
  (`conformance/*_evidence.py`): each writes a new corpus, reads it back unchanged
  and replays it natively. The corpora they wrote are frozen, and `tests.frozen` and
  the verdict cover them at different cadences.

Each target runs ordinary pytest on a cache miss. Its explicit source files,
Python/pytest, native tools, Lean artifacts and command determine its Nix identity.
Successful outputs retain pytest's JUnit XML. There is no Python cache validator or
coverage-report gate. Nix sandboxing is enabled, with fallback disabled.

Each target declares only the inputs that its tests read. The conformance targets
(`model`, `frozen`, `harness`, `sample` and `upstream`) receive only the SQL frontend
modules listed in `tests/conformance_frontend.json`, so a change to other Python
code, for example under `tools/`, keeps their results.
`tests/test_conformance_frontend.py` checks that list against the actual imports.
Each mutant suite receives only the Python modules that its tests import, which
`tests/nix_mutant_inputs.json` lists for each suite, and the three Lean packages; it reads no
judge data or corpus. `tests/test_mutant_suite_inputs.py` checks the lists against the
imports and the Nix source tree of each suite. During a manual audit, a model edit invalidates
every mutant suite because the translation program of the `conformance` runtime is built
from the whole model package.
Only `tests.frozen` (and the `corpora`, `sample` and `upstream` targets that read them) depend on
the large frozen corpora and retained reports.

While ADR 0010 is implemented, each pull request records its CI job times next to
the latest comparable `main` run, and a big increase (starting threshold: 20 % or
2 minutes for a job) is explained before the merge (ADR 0010 section 11).

The frozen corpora are the numbered corpora and the synthetic workload corpus that
`judge/claims.json` claims. The judge lock protects the bytes of a corpus once its
judge pull request adds the lock entry (ADR 0011, "Verdict of the development claims"
below).
`conformance.corpus.load` decodes a locked corpus without validating it again.
Any other directory, such as a copy, a capture or a new freeze, gets the
complete validation (`conformance.corpus.validated_load`). `tests.corpora`
(`tests/conformance_locked_corpora_test.py`) runs the complete validation on
each locked corpus. Its inputs are only the claims, the corpora, the SQL
frontend and the conformance modules that the validation imports, so it runs
again when a corpus changes, which is in the pull request that changes the
judge lock. A module missing from its input list fails it with an import error.

Each test has a 300-second limit (`pytest-timeout`), so a hung test fails with its
own name. The S6 tests that compile a chain of fixture modules have a 600-second limit, and so does the progress test on
corpus 5, which processes each case of the corpus (#546). Nix runs several targets at the same time, so a target's total time
depends on the other targets; its 1200-second limit (2400 seconds on macOS, where
the suites run about twice as slowly) only guards against a hang outside a test.

On Linux, the recipes that build test suites stop `nix-build` after 3300 seconds.
Runs [50129814614](https://github.com/vihren-dev/belay/actions/runs/50129814614)
and [50355258360](https://github.com/vihren-dev/belay/actions/runs/50355258360)
hit the previous 2700-second limit with SELECT at 89%. On macOS, a run of all
suites takes about 57 minutes and the build limit is 4500 seconds. On both
systems a single suite times out first, so the report names the suite.
`tests/test_recipe_limits.py` checks this order. They run
`timeout --foreground`, which keeps `nix-build` in the caller's process group, so
the deadline of a CI phase also stops `nix-build`.

The remaining cheap source cases run in one pytest invocation. Cases marked
`requires_nix` (source identities, test-target commands, environment snapshots)
run in `just test-nix`; CI selects it for changes to build
definitions and shared test infrastructure. Tests use trusted repository fixtures; no
sandbox is supplied or tested. Nix daemon tests run on the host.
Cheap unit tests rerun normally. Direct `just test-cases FILE` always executes
pytest, even if the corresponding Nix target is already cached.
Development `just test` selects `developmentTests`, the same targets except
`tests.model` and the suites split from it (`tests.columnDefaults`,
`tests.schemaChanges`, `tests.queries` and the two coverage suites), `tests.frozen` and
`tests.corpora`. `tests/nix_suites.json` assigns test files to Nix and supplies the
host `--source-checks` exclusion list. Source-owned conformance checks remain
fresh. The infrastructure and full scopes run all regular Nix targets.

The pinned cache-nix-action restores the Nix store on every applicable run.
Only main pushes and nightly runs save caches after their checks. The cache key is the platform, the Nix pins, the run class and a hash of
the tracked files (`git ls-files --stage`) except `plans/` and `reviews/`. Each job calculates
this hash directly after the checkout, so files that later steps write into the checkout, such
as Python caches, cannot change the key, and the check, mutants and publishing jobs of a commit
use the same key within one run. A separate `nightly` key lets a scheduled
run save additional suites even when a `change` cache exists for the same
tree. Both classes use the same fallback prefix. A cache hit can still require builds for suites that the earlier run omitted. Other runs restore the newest visible matching store for their platform and pins.
Pull requests and manual runs do not save caches. When the check of a main push
or nightly run fails or is cancelled, the job saves its store with the key
`nix-tests-v2-SYSTEM-PINS-CLASS-unchecked-TREE`, so that the next run does not build the
same outputs again. The restore prefix of later runs finds this store too. Nix, not the GitHub cache
key, determines which outputs can be reused; changing a declared input creates a
different test derivation.

The check job also substitutes from the publicly readable Vihren Attic cache,
`https://cache.vihren.dev/sqlite-verifier`, trusting only its signing key
`sqlite-verifier:XgeRqTIGBEw3VP8GPrzSvdU+5t1lJz7uEMhIG1lh7QE=` in addition to
cache.nixos.org. Reads need no credentials, so fork pull requests use it too.
`connect-timeout = 5` and `fallback = true` make an unreachable cache or a failed
download fall back to a local build; substitution fallback is unrelated to
`sandbox-fallback`, which stays disabled.

After the checks of a `main` push or nightly run, the `publish-nix-store` job
restores the Linux store that the check job saved and uploads its
paths with the pinned Attic client. The cache action saves a store with the check
job's key only after a passed check job, and the job never restores an "unchecked"
store, so a platform publishes only a store that a passed check saved,
in this run or in an earlier run of the same tree. A cancelled run publishes nothing. Attic skips paths
that cache.nixos.org already provides. Only that job uses the `attic-publish`
environment, which deploys only from `main` and holds `ATTIC_WRITE_TOKEN`; pull
request and manual jobs never receive the token. The job may fail or reach
its 60-minute limit without failing the workflow, and it changes no check
result. A missing saved store uploads nothing, and the job log shows a warning. The cache, its token rotation and
server operation are maintained in the devops repository
(`docs/vihren-demo/attic-ops.md`). An earlier attempt uploaded inside the check
job and was rolled back ([record](../../plans/20260929-attic-ci.status.md)).

Before the save, `tools/ci_store_gc.py` registers garbage-collector roots for the
test targets, the conformance runtime, base API reference (`apiReferenceBase`),
development shell and flake inputs of the current commit, and removes every other
store path. The base API reference and its doc-gen4 build input add about 53 MB
compressed for each platform. Nix keeps the outputs of rooted
derivations' build inputs (`keep-outputs`). Without this step the store kept every
older commit's outputs and grew to 5.8 GB for Linux, while one commit needs about
1.4 GB compressed; GitHub keeps at most 10 GB of caches for a repository, so the
platform caches evicted each other. A path removed by mistake costs a rebuild in a
later run and cannot change a result. The step may fail without failing the job.

Host JUnit reports, cached Nix test outputs and CI phase diagnostics are
retained for 14 days. Pytest's exit status decides success. `tools/ci_checks.py`
writes the output of each phase to the job log while the phase runs, and keeps it in
`build/ci-phases/PHASE/`. After the checks phase, also when it fails,
`tools/test_reports.py` writes a summary to the log and to the job summary page.
For each JUnit report it gives the tests, failures and time, and whether the suite
ran in this job or Nix reused it from an earlier build, by the report's timestamp. It
also lists the ten slowest test cases that ran in this job. Individual subprocess and whole-command deadlines remain
bounded: a timed-out command's process group is killed, and the output read before
the kill is kept, also when a process outside the group keeps the pipes open. The hosted job limit is 105 minutes on Linux and 120 minutes on macOS, including the reference phase, runtime,
complete checks, setup and artifact retention. Child limits
are individual upper bounds; their sum is not a promised job duration. Individual suite and command limits remain unchanged.
Superseded ordinary runs are cancelled; manual and scheduled runs are not.

The matrix follows GitHub's documented native runner architectures:
`ubuntu-22.04` is x64 (`x86_64-linux`), and `macos-15` is Apple Silicon
(`aarch64-darwin`). GitHub retired the `macos-14` image on 2026-11-02. Each job also checks Nix's actual host system before building.
See [GitHub's hosted runner reference](https://docs.github.com/en/actions/reference/runners/github-hosted-runners).
Runner image updates remain controlled by GitHub; project dependencies are pinned
separately in `nix/flake.lock` and `lean-toolchain`.

Action commits were resolved from official repository tag references on
2026-09-24: `actions/checkout` v6, `cachix/install-nix-action` v31 (an annotated
tag, dereferenced to its commit), and `actions/upload-artifact` v4. The workflow
pins the full commits rather than floating tags. Checkout does not persist
credentials, and the workflow requests read-only repository content permission.

The main ruleset requires `Check (x86_64-linux)` and `Check (aarch64-darwin)`
and requires a branch to be up to date before it merges.

## Verdict of the development claims

The `Verdict` workflow (`.github/workflows/verdict.yml`) runs on every pull
request, including documentation-only ones (ADR 0011), main pushes, manual
runs and version tags. Ruleset 23934665 requires Verdict. It runs
`nix-build integrity/judge.nix -A verdict` and nothing else on its host, and it
restores no GitHub Actions cache.

`integrity/judge.nix` first compares each part of the judge with
`integrity/judge.lock.json`: the judge code and `judge/claims.json`, each claimed
corpus, and the native SQLite oracle (`nix/sqlite.nix` with `nix/flake.lock`).
A changed part stops the job with its name. Then three Nix builds run: the judge
writes the subject's inputs, the subject (`conformance.predict`) predicts from
those inputs in a build without the corpora, and the judge checks the claims.
`verdict-report` keeps the counts and every verdict for 14 days.

`just verdict` builds the same verdict locally. `just judge-lock` prints the
current lock values. A change to the judge, the claims, a corpus or the oracle
updates `integrity/judge.lock.json` in its own pull request, which the owner
approves; `.github/CODEOWNERS` lists the lock, `integrity/judge.nix` and the
workflows.

### SQLite proof regressions

Run `just test-proof-regressions` after changing the resolver or the new
statement interpreter. This runs the Nix suites for SELECT, S6, proof
costs and migration. Check the original expression completeness,
table-rebuild and session-preservation examples at their existing limits.
The comparison compiles each bridge module with at most 100,000
heartbeats and a 45-second deadline. Check the transaction and cleanup claims
for logical axioms only. The command reuses the same suite results as full verification.
A cache hit verifies the same inputs. It provides no new timing sample.
