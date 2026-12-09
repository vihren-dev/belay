# The conformance suites and the tools that run their native SQLite oracles.
{ pkgs, root, fs, suite, frontend, conformance, native, conformanceNative, inputs,
  mutantSuites, mutantSuiteTimeoutSeconds }:
let
  inherit (inputs) claims lockedCorpora mutantInputs modelInputs frozenData corpusModules;
  modelTools = [ native.sqlite native.sqlite346 native.sqlite3534 ];
in {
  sample = suite "sample" {
    inputs = frontend ++ [
      claims
      (root + /tests/native_worker_fixtures.py)
      (root + /conformance/corpus-v5)
      (root + /conformance/synthetic-workload)
    ] ++ map (name: root + "/conformance/${name}.py") [
      "replay_tiers" "native_workers" "corpus" "corpus_shards" "corpus_workers" "corpus_evidence" "corpus_acquisition" "locked_corpora" "case_format"
      "replay_support"
      "workload" "workload_inputs" "execution_profile" "native_limits" "native_replay" "replay_scope" "profile_scope" "record_versions" "record_counters" "record_parser" "sql_text" "model_check"
      "native_record" "native_observation" "native_acquisition" "native_connection" "native_library" "native_clock" "native_storage"
      "native_probe" "native_ordering" "query_window" "native_metadata" "native_statements" "native_statement_end" "native_counters"
      "native_bindings" "native_call_recording" "upstream_bindings" "upstream_binding_policy"
      "native_binding_types" "native_binding_validation"
      "upstream_helpers" "model_assertions" "native_trace" "freeze_validation"
      "upstream_catalog" "upstream_sampling" "upstream_profiles" "freeze_profiles"
      "upstream_result_values" "upstream_fidelity" "upstream_display"
    ];
    runtime = conformance;
    tools = [ native.sqlite ];
  };
  # Complete validation of the locked frozen corpora. The inputs are only the claims, the
  # corpora and the modules that the validation imports, so a change elsewhere reuses the
  # result. A module missing from this list fails the suite with an import error.
  corpora = suite "corpora" {
    inputs = frontend ++ [ claims ] ++ lockedCorpora ++ corpusModules;
    runtime = pkgs.emptyDirectory;
  };
  upstream = suite "upstream" {
    inputs = frontend ++ [
      (root + /tests/conformance_freeze_capture.py)
      (fs.fileFilter (file: file.hasExt "py" || file.hasExt "tcl") (root + /conformance))
      claims
      (root + /conformance/requirements-3.51.0.json)
      (root + /conformance/corpus-v1)
      (root + /conformance/corpus-v2)
      (root + /conformance/corpus-v3)
      (root + /conformance/corpus-v4)
      (root + /tools/__init__.py)
      (root + /tools/check_resources.py)
      (root + /nix/flake.nix)
      (root + /nix/flake.lock)
      (root + /nix/sqlite.nix)
      (root + /nix/dev-shell.nix)
      (root + /nix/pytest-reportlog.nix)
      (root + /build-support/conformance-native.nix)
      (root + /tests/upstream_profile_calls.test)
      (root + /tests/upstream_helper_calls.test)
      (root + /tests/upstream_context_calls.test)
      (root + /tests/upstream_attachment_calls.test)
      (root + /tests/upstream_nondeterminism_calls.test)
      (root + /tests/upstream_storage_calls.test)
      (root + /tests/upstream_fidelity_calls.test)
      (root + /tests/upstream_sampling_calls.test)
      (root + /tests/upstream_external_calls.test)
      (root + /tests/upstream_source_calls.test)
      (root + /tests/upstream_registered_calls.test)
      (root + /tests/upstream_value_calls.test)
      (root + /tests/upstream_binding_calls.test)
    ];
    runtime = conformance;
    tools = [ native.sqlite conformanceNative.fixture ];
    environment.CONFORMANCE_UPSTREAM = conformanceNative.upstream;
  };
  # The old `model` suite is four suites, one for each area of the model: on hosted macOS it took
  # more than its 1200 s limit (#353). Each suite should take at most half of the limit there.
  # `compile_checks` is in `tests/shared_table_shape_test.py`, a test file of `schemaChanges`.
  # tests/model_run_imports_test.py reads the imports of the conformance package's Lean files.
  model = suite "model" {
    inputs = modelInputs ++ [ (root + /tests/shared_table_shape_test.py) (fs.difference
      (fs.fileFilter (file: file.hasExt "lean") (root + /packages/verifier-conformance))
      (fs.maybeMissing (root + /packages/verifier-conformance/.lake))) ];
    runtime = conformance;
    tools = modelTools;
  };
  columnDefaults = suite "columnDefaults" {
    inputs = modelInputs ++ [ (root + /tests/shared_table_shape_test.py) ];
    runtime = conformance;
    tools = modelTools;
  };
  schemaChanges = suite "schemaChanges" {
    inputs = modelInputs;
    runtime = conformance;
    tools = modelTools;
  };
  queries = suite "queries" {
    inputs = modelInputs;
    runtime = conformance;
    tools = modelTools;
  };
  # The kernel proofs of the authored coverage cases (tests/conformance_*_coverage_test.py), in two
  # suites. With them the `model` suite took 840 s locally and more than 1160 s on hosted macOS, near
  # its limit; now the three suites each take about a third of that.
  coverageStatements = suite "coverageStatements" {
    inputs = modelInputs ++ [ (root + /tests/coverage_case_support.py) ];
    runtime = conformance;
    tools = modelTools;
  };
  coverageFeatures = suite "coverageFeatures" {
    inputs = modelInputs ++ [ (root + /tests/coverage_case_support.py) ];
    runtime = conformance;
    tools = modelTools;
  };
  frozen = suite "frozen" {
    inputs = modelInputs ++ frozenData;
    runtime = conformance;
    tools = modelTools;
  };
  harness = suite "harness" {
    inputs = modelInputs;
    runtime = conformance;
    tools = modelTools;
  };
  # The round trips of the corpus writers of the authored cases; a scheduled suite.
  writers = suite "writers" {
    inputs = modelInputs;
    runtime = conformance;
    tools = modelTools;
  };
} // pkgs.lib.genAttrs mutantSuites (name: suite name {
  inputs = mutantInputs name;
  runtime = conformance;
  tools = modelTools;
  timeout = mutantSuiteTimeoutSeconds;
})
