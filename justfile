# Shared entry points. direnv loads the development shell (.envrc, shell.nix) when you change
# into the repository; outside direnv, enter `nix develop path:./nix` once for a batch of checks.
#
# `timeout --foreground` keeps nix-build in the caller's process group, so a caller that kills
# the group on its deadline (tests/runtime_support.py) stops nix-build too. Nix builds run in
# the Nix daemon, so the children that --foreground leaves alone are not builders. The recipes
# that build test suites use suite_build_limit.

# Seconds for a nix-build of test suites: more than the per-suite limit in
# build-support/tests.nix, so a suite that hangs fails with its own name. Nix runs the suites in
# parallel. Linux runs 50129814614 and 50355258360 hit the 45-minute build limit
# with SELECT at 89%. Allow 55 minutes, leaving 20 minutes in the checks phase
# for other recipes. Hosted macOS needs about 57 minutes (run 43689805510).
suite_build_limit := if os() == "macos" { "4500" } else { "3300" }
# Seconds for a nix-build of one mutant suite: more than its limit in build-support/tests.nix.
mutant_build_limit := "3000"
# Seconds for the host Nix tests, including the cold local build.
host_nix_limit := "3300"
default:
    @just --list

# Resource checks never delete caches or user data.
resources:
    python3 tools/check_resources.py

# Prepare the pinned conformance runtime through the same Nix build that the tests use.
setup: build

# Build the conformance runtime at build/conformance, the default runtime root of the test recipes.
build: resources conformance-build

# Run an explicitly selected scenario without rebuilding its prerequisites.
[positional-arguments]
test-cases *args:
    python3 -m pytest --runtime-root "${SQLITE_VERIFIER_RUNTIME_ROOT:-$PWD/build/conformance}" "$@"

# Build the conformance runtime: the toolchain, the model, the conformance runner and the translation program, which contains the parser library.
conformance-build:
    mkdir -p build
    timeout --foreground 900 nix-build build-support/default.nix -A conformance --out-link build/conformance --extra-experimental-features 'nix-command flakes'

# Build the checked library reference from an exact source commit, without hosting it.
# The limit is 60 minutes: without a saved store, the macOS CI runner builds the model package
# and doc-gen4 first, and on 2026-11-10 it did not finish in 30 minutes.
[positional-arguments]
reference revision: resources
    mkdir -p build
    timeout --foreground 3600 nix-build build-support/default.nix -A apiReference --argstr referenceRevision "$1" --out-link build/api-reference --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Record live prototype evidence; W3 remains an owner decision after reviewing it.
[positional-arguments]
conformance *args: conformance-build
    timeout 420 python3 -m conformance.pipeline --runtime-root build/conformance --output build/conformance-evidence "$@"

# List selected scenarios without building or executing fixtures.
[positional-arguments]
test-list *args:
    python3 -m pytest --collect-only -q "$@"

# Check pinned tools through the same scenario interface.
smoke:
    timeout --foreground 15 python3 -m pytest tests/test_toolchain_smoke.py --runtime-root "${SQLITE_VERIFIER_RUNTIME_ROOT:-$PWD/build/conformance}"

# Fresh development replay includes every authored/synthetic case and a stable upstream sample.
test: build documentation-inventory test-source
    python3 -m tools.observability_nix --timeout {{suite_build_limit}} nix-build build-support/default.nix -A developmentTestReports --out-link build/nix-tests --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Test the optional SQLite importer as a standalone Lake dependency.
test-native-import: resources
    mkdir -p build
    python3 -m tools.observability_nix --timeout {{suite_build_limit}} nix-build build-support/default.nix -A tests.nativeImport --out-link build/native-import-report --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Run the PR baseline plus any directly changed suites selected by CI.
test-pr: build documentation-inventory test-source
    python3 -m tools.observability_nix --timeout {{suite_build_limit}} nix-build tests/verification.nix -A prTestReports --argstr prExtra "${BELAY_PR_EXTRA:-[]}" --out-link build/nix-tests-pr --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Run historical and surface checks, reserving exhaustive proof costs for release.
test-nightly: build documentation-inventory test-source
    python3 -m tools.observability_nix --timeout {{suite_build_limit}} nix-build tests/verification.nix -A nightlyTestReports --out-link build/nix-tests-nightly --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Verify a release locally. CI runs the locked verdict in a separate trusted job.
test-release: test-full test-nix test-scheduled-checks verdict

# Run all regular model and historical evidence checks.
test-full: build documentation-inventory test-source
    python3 -m tools.observability_nix --timeout {{suite_build_limit}} nix-build build-support/default.nix -A testReports --out-link build/nix-tests-full --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Check every authored public declaration, constructor and field in the compiled import closure.
documentation-inventory: resources
    mkdir -p build
    timeout --foreground 900 nix-build build-support/default.nix -A publicDocumentation --out-link build/public-documentation --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Browse theorem statements and completed proof dependencies from the selected compiled libraries.
theorem-dependencies: resources
    mkdir -p build
    timeout --foreground 1800 nix-build build-support/default.nix -A theoremDependencies --out-link build/theorem-dependencies --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Test ownership is shared with Nix; all source-owned checks run on the host.
test-source: test-foundations test-relational
    timeout --foreground 600 python3 -u -m pytest -v tests -m "not requires_nix" --source-checks --runtime-root "${SQLITE_VERIFIER_RUNTIME_ROOT:-$PWD/build/conformance}" --junitxml build/test-results/source.xml

# Review the full PR (default: trunk() to @-) with the other agent tool against docs/development/review-checklist.md (REVIEWER= overrides).
[positional-arguments]
review *args:
    python3 -m tools.review "$@"

# Record what happened to one review finding: fixed, rejected REASON, or deferred REASON.
[positional-arguments]
review-resolve *args:
    python3 -m tools.review_log "$@"

# Print the current judge lock values (ADR 0011); an owner-approved pull request writes them to integrity/judge.lock.json.
judge-lock:
    nix-instantiate --eval --strict --json integrity/judge.nix -A current | python3 -m json.tool --sort-keys --indent 1

# Count the claimed-corpus cases that each model restriction keeps out of scope.
restriction-costs:
    timeout --foreground 1800 nix-build integrity/judge.nix -A predictions --out-link build/predictions --extra-experimental-features 'nix-command flakes' >&2
    python3 -m conformance.restriction_costs --predictions build/predictions

# Write the generated C of the parser library into parser/generated with Nix from the release archives (ADR 0029); run it on Linux after a change to parser/dialects.json or a generator, and commit the result.
parser-sources:
    mkdir -p build
    timeout --foreground 900 nix-build build-support/default.nix -A parserLibrary.generated --out-link build/parser-generated --extra-experimental-features 'nix-command flakes'
    rm -rf parser/generated
    cp -R --no-preserve=mode,ownership build/parser-generated/. parser/generated

# Build the Lean packages incrementally with Lake in the shell of shell.nix: the targets that model work can break.
# A warning in a package that a consumer project builds fails the build (issue #372).
dev-build: _dev-shell-warning
    cd packages/belay-foundations && lake build --wfail BelayFoundations
    cd tests/foundations && lake build --wfail FoundationTests
    cd packages/belay-relational && lake build --wfail BelayRelational
    cd packages/belay-core && lake build --wfail Belay.Core
    cd packages/belay-sqlite-model && lake build --wfail Belay.Sqlite.Model Belay.Sqlite.Model.Codec
    cd packages/belay-sqlite-text && lake build --wfail BelaySqliteText BelaySqliteText:shared parserLibrary:shared belay-sqlite-translate
    cd packages/verifier-conformance && lake build VerifierConformance conformance-runner
    cd packages/belay && lake build --wfail Belay Belay:shared
    cd tests/relational && lake build --wfail RelationalTests
    cd tests/model && lake build --wfail ModelExamples

# Run the judge with locally built programs over all claimed corpora or the named ones; not evidence, `just verdict` decides.
[positional-arguments]
dev-verdict *corpora: _dev-shell-warning
    cd packages/belay-sqlite-text && lake build belay-sqlite-translate
    cd packages/verifier-conformance && lake build conformance-runner
    mkdir -p build/dev/runtime/.lake/build/bin
    cp -f packages/belay-sqlite-text/.lake/build/bin/belay-sqlite-translate packages/verifier-conformance/.lake/build/bin/conformance-runner build/dev/runtime/.lake/build/bin/
    python3 -c 'import json, sys; c = json.load(open("judge/claims.json")); c["corpora"] = {n: c["corpora"][n] for n in sys.argv[1:] or c["corpora"]}; json.dump(c, open("build/dev/claims.json", "w"))' "$@"
    python3 -m judge run --root . --claims build/dev/claims.json --report build/dev/report.json -- python3 -m conformance.predict --runtime build/dev/runtime

# Warn when the shell of shell.nix, which has the pinned Lean toolchain, is not loaded.
_dev-shell-warning:
    @[ -n "${BELAY_DEV_SHELL:-}" ] || echo "warning: this is not the shell of shell.nix. Change into the repository so that direnv loads it, or ask the owner to run 'direnv allow' there." >&2

# Run the locked judge on this commit's subject, as the verdict job does.
verdict:
    timeout --foreground 1800 nix-build integrity/judge.nix -A verdict --out-link build/verdict

# Report per checklist condition how often it fired and what happened to its findings.
[positional-arguments]
review-stats *args:
    python3 -m tools.review_stats "$@"

# Check Nix source identities, test-target commands and environment snapshots.
# Collection reads the installed package list even for tests excluded by the marker.
# The local-loop test allows 2520 seconds across its builds, binaries, metadata and verdict.
# tests/test_recipe_limits.py checks the reserve for the other host tests and collection.
test-nix: conformance-build
    timeout --foreground {{host_nix_limit}} python3 -u -m pytest -v tests -m requires_nix --runtime-root "${SQLITE_VERIFIER_RUNTIME_ROOT:-$PWD/build/conformance}" --junitxml build/test-results/nix.xml

# Run all scheduled suites (tests/nix_scheduled_suites.json), which pull requests skip, also the
# mutant suites that CI runs in their own job.
test-scheduled:
    mkdir -p build
    python3 -m tools.observability_nix --timeout {{mutant_build_limit}} nix-build build-support/default.nix -A scheduledTestReports --out-link build/nix-tests-scheduled --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Run the scheduled suites of the check job: all but the mutant suites (tests/nix_mutant_suites.json).
test-scheduled-checks:
    mkdir -p build
    python3 -m tools.observability_nix --timeout {{suite_build_limit}} nix-build build-support/default.nix -A scheduledCheckReports --out-link build/nix-tests-scheduled --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Run one mutant suite of tests/nix_mutant_suites.json, as its CI job does.
test-mutants suite:
    mkdir -p build/nix-tests-mutants
    python3 -m tools.observability_nix --timeout {{mutant_build_limit}} nix-build build-support/default.nix -A "scheduledTests.{{suite}}" --out-link "build/nix-tests-mutants/{{suite}}" --option sandbox true --option sandbox-fallback false --extra-experimental-features 'nix-command flakes'

# Refresh into build/, then review and assign a new corpus version before freezing.
conformance-upstream: conformance-build
    timeout --foreground 900 nix-build build-support/default.nix -A conformanceNative.fixture --out-link build/testfixture --extra-experimental-features 'nix-command flakes'
    timeout --foreground 900 nix-build build-support/default.nix -A conformanceNative.upstream --out-link build/upstream-sqlite --extra-experimental-features 'nix-command flakes'
    timeout 900 python3 -m conformance.upstream_pilot --fixture build/testfixture/bin/testfixture --upstream build/upstream-sqlite --output build/upstream-pilot --pattern 'alter*.test' --pattern 'e_*.test'

# Select native fixture storage explicitly; Linux full replay can opt in to tmpfs.
conformance-corpus temporary_root: conformance-build
    timeout 420 python3 -m conformance.corpus conformance/corpus-v5 --runtime-root build/conformance --native-check --temporary-root {{quote(temporary_root)}} --output build/corpus-progress.json

# The transaction/DML profiling gate is recorded in the W3/W4 status and reports.
conformance-generate: conformance-build
    timeout 120 python3 -m conformance.generate

conformance-mutations: conformance-generate
    timeout 180 python3 -m conformance.mutation_check build/generated/cases.jsonl --output build/generated/mutations.json

conformance-long: conformance-build
    timeout 600 python3 -m conformance.generate --examples 500 --steps 25 --output build/generated-long

# Versioned requirement extraction uses the vendored, release-tagged docsrc archive.
conformance-requirements:
    timeout --foreground 900 nix-build build-support/default.nix -A conformanceDocs --out-link build/conformance-docs --extra-experimental-features 'nix-command flakes'
    python3 -m conformance.requirement_inventory build/conformance-docs/docinfo.db build/requirements-3.51.0.json

# Classify every frozen case without performing fresh native replay.
conformance-progress: conformance-build
    timeout 420 python3 -m conformance.progress --runtime-root build/conformance --output build/corpus-v5-progress.json

# Supply llvm-cov's executable path and a fresh output directory for each measurement.
conformance-coverage llvm_cov output: conformance-generate
    timeout --foreground 900 nix-build build-support/default.nix -A conformanceCoverage --out-link build/model-coverage --extra-experimental-features 'nix-command flakes'
    timeout --foreground 900 nix-build build-support/default.nix -A conformanceNative.coverage --out-link build/native-coverage --extra-experimental-features 'nix-command flakes'
    timeout 300 python3 -m conformance.measure_coverage --llvm-cov {{quote(llvm_cov)}} --output {{quote(output)}}

# Build external clients and inspect proof and runtime dependencies.
test-foundations:
    timeout --foreground 600 nix-build build-support/default.nix -A foundationsTests -A foundationsAudit --no-out-link --option sandbox true --option sandbox-fallback false

# Cache deterministic acceptance, including the SQLite comparison.
test-relational:
    timeout --foreground 900 nix-build build-support/default.nix -A relationalTests -A relationalAudit -A relationalDifferential --no-out-link --option sandbox true --option sandbox-fallback false

# Cache the benchmark inputs and launcher only. Run the measurement outside Nix.
test-relational-integration: test-relational
    runner=$(timeout --foreground 600 nix-build build-support/default.nix -A relationalBenchmark --no-out-link --option sandbox true --option sandbox-fallback false) && timeout --foreground 90 "$runner/bin/relational-bench"
