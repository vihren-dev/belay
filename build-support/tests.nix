# Independent pytest targets: Nix owns isolation, dependency identity and reuse.
{ pkgs, leanToolchain, modelPackage, parserLibrary, conformance, root ? ../.
# Lean package outputs by their folder in the repository layout (default.nix); the `packages` suite replays them.
, leanPackages
# The surface package and the text package below it; the `surface` suite checks them.
, surfacePackage, textPackage
, native ? import ../nix/sqlite.nix { inherit pkgs; }
, conformanceNative ? import ./conformance-native.nix { inherit pkgs; }
}:
let
  fs = pkgs.lib.fileset;
  sources = import ./sources.nix { inherit (pkgs) lib; inherit root; };
  # The C of the parser library at `parser/` of the surface root: Lake replays the text package
  # there, and its lakefile reaches the C by `../../parser` (ADR 0023, D2).
  parserSources = sources.parser;
  common = map (name: root + "/${name}") [
    "pytest.ini" "conftest.py" "tests/__init__.py" "tests/runtime_support.py" "tests/runtime_fixtures.py"
    "tools/__init__.py" "tools/observability_pytest.py" "tools/observability_provenance.py" "tools/observability_records.py"
    "tools/observability_spool.py" "tools/observability_upload.py" "tools/observability_logs.py"
  ];
  python = name: pkgs.python3.withPackages (ps: [ ps.pytest ps.pytest-timeout
    (pkgs.callPackage (root + /nix/pytest-reportlog.nix) {}) ]
    ++ pkgs.lib.optional (name == "model") ps.hypothesis);
  # Each test has its own limit, so a hang fails with the name of the test. Nix runs suites
  # in parallel, so the suite limit only guards against a hang outside a test and must not
  # depend on how many suites share the CPU (reports/20261006-hosted-model-timeout/README.md).
  testTimeoutSeconds = 300;
  # Hosted macOS runs the suites about 2.1 times slower than Linux: the `surface` suite took 444 s
  # locally and 932 s there, and `surfaceS6` stopped at 1200 s after 69 of 84 tests (#396). The
  # suites still run in parallel there, so the check stays inside the job's limit of 120 minutes.
  suiteTimeoutSeconds = if pkgs.stdenv.hostPlatform.isDarwin then 2400 else 1200;
  # A mutant suite (tests/nix_mutant_suites.json) runs alone on its own CI runner, and its tests
  # take about 4 minutes each there, so it gets a larger limit; each test keeps its own limit.
  mutantSuiteTimeoutSeconds = 2700;
  # Print the first reported mutation failure before later groups exhaust the suite budget.
  mutantSuites = builtins.fromJSON (builtins.readFile (root + /tests/nix_mutant_suites.json));
  # The SQL frontend modules that the conformance suites import.
  # tests/test_conformance_frontend.py checks this list against the actual imports.
  frontend = map (name: root + "/${builtins.replaceStrings [ "." ] [ "/" ] name}.py")
    (builtins.fromJSON (builtins.readFile (root + /tests/conformance_frontend.json)));
  # The package outputs in the repository layout. Each package folder is a real folder, so the relative
  # paths of its requirements resolve here; its entries link to the store, because Lake must not write.
  packageRoot = pkgs.runCommand "belay-test-packages" {} ''
    mkdir -p "$out"
    ln -s ${leanToolchain} "$out/lean"
    ${pkgs.lib.concatStrings (pkgs.lib.mapAttrsToList (path: package: ''
      mkdir -p "$out/${path}"
      for entry in $(ls -A ${package}); do ln -s "${package}/$entry" "$out/${path}/$entry"; done
    '') leanPackages)}
  '';
  # The compiler and the built documentation tool, for the inventory's fixture tests.
  documentationRoot = pkgs.runCommand "belay-test-documentation" {} ''
    mkdir -p "$out/packages"
    ln -s ${leanToolchain} "$out/lean"
    ln -s ${leanPackages."packages/public-doc-tools"} "$out/packages/public-doc-tools"
  '';
  # The surface (ADR 0016, D1) in the repository layout, with the text package and the model.
  surfaceRoot = pkgs.runCommand "belay-test-surface" {} ''
    mkdir -p "$out/packages"
    ln -s ${leanToolchain} "$out/lean"
    ln -s ${surfacePackage} "$out/packages/belay"
    ln -s ${textPackage} "$out/packages/belay-sqlite-text"
    ln -s ${modelPackage} "$out/packages/belay-sqlite-model"
    ln -s ${parserSources} "$out/parser"
    # The files of the top-level package, at their paths in the repository: the tests of a
    # requirement on the repository root copy them into their layout.
    for entry in $(ls -A ${sources.rootPackage}); do ln -s "${sources.rootPackage}/$entry" "$out/$entry"; done
  '';
  # The layer test reads the Lean files and lakefiles of every package and the Nix build.
  packageSources = map (package: fs.difference (fs.fileFilter (file: file.hasExt "lean" || file.hasExt "toml")
    (root + "/packages/${package}")) (fs.maybeMissing (root + "/packages/${package}/.lake")))
    (builtins.attrNames (pkgs.lib.filterAttrs (_: type: type == "directory") (builtins.readDir (root + /packages))));
  suite = name: { inputs, runtime, tools ? [], environment ? {}, timeout ? suiteTimeoutSeconds }:
    let
      files = (builtins.fromJSON (builtins.readFile (root + /tests/nix_suites.json))).${name};
      file = builtins.head files;
      extraFiles = builtins.tail files;
    in pkgs.stdenvNoCC.mkDerivation ({
      pname = "belay-test-${name}";
      version = "1";
      src = fs.toSource { inherit root; fileset = fs.unions (common ++ [ (root + "/${file}") ] ++ (map (name: root + "/${name}") extraFiles) ++ inputs); };
      nativeBuildInputs = [ (python name) ] ++ tools;
      dontConfigure = true;
      dontBuild = true;
      installPhase = ''
        export HOME="$TMPDIR"
        export PYTEST_DISABLE_PLUGIN_AUTOLOAD=1
        export BELAY_OBSERVABILITY_BUILD=1
        export BELAY_OBSERVABILITY_SPOOL="$out/observability"
        set +e
        timeout ${toString timeout} python3 -m pytest ${file} ${pkgs.lib.concatStringsSep " " extraFiles} --runtime-root ${runtime} \
          -p no:cacheprovider -p pytest_timeout --timeout=${toString testTimeoutSeconds}${pkgs.lib.optionalString (builtins.elem name mutantSuites) " --exitfirst"} \
          --junitxml "$out/junit.xml" -v --durations=10
        status=$?
        set -e
        # Failed outputs cannot enter the store; export stopped producers through the build log.
        if [ "$status" -ne 0 ]; then python3 -m tools.observability_logs || true; fi
        exit "$status"
      '';
    } // environment);
  # Locked frozen corpora (ADR 0011): each import of conformance.corpus reads the judge's claims.
  claims = root + /judge/claims.json;
  lockedCorpora = map (entry: root + "/${entry.path}")
    (builtins.attrValues (builtins.fromJSON (builtins.readFile claims)).corpora);
  # A mutant suite reads the Python modules that its tests import, which
  # tests/nix_mutant_inputs.json lists and tests/test_mutant_suite_inputs.py checks (#330).
  # Mutants rebuild changed copies of the two Lean packages, so the suites read their
  # complete sources, without local build outputs in `.lake`.
  mutantModules = builtins.fromJSON (builtins.readFile (root + /tests/nix_mutant_inputs.json));
  mutantInputs = name: map (module: root + "/${builtins.replaceStrings [ "." ] [ "/" ] module}.py") mutantModules.${name}
    ++ map (package: fs.difference (root + "/packages/${package}")
    (fs.maybeMissing (root + "/packages/${package}/.lake"))) [ "belay-sqlite-model" "verifier-conformance" ];
  # Inputs shared by the suites of the old single model suite and the suites that read the same modules.
  modelInputs = frontend ++ [
    claims
    (root + /tests/conformance_freeze_capture.py)
    (fs.fileFilter (file: file.hasExt "json") (root + /conformance/cases))
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/Execution.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Dispatch/Execution.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Values/Scalar/LiteralData.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Rows/LiteralData.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/StatementRun.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Writes/StatementRun.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Writes/InsertSelectRun.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Dispatch/StatementStep.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Programs/Scripts/StatementStep.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/SqlAdvance.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Dispatch/SqlAdvance.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Programs/Scripts/SqlAdvance.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/SqlExecution.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Programs/Clock/SqlExecution.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/StatementOutput.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Columns/StatementOutput.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Programs/Scripts/StatementOutput.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Programs/Scripts/PossibleOutput.lean)
    (root + /packages/verifier-conformance/VerifierConformance/Programs/Scripts/Trace.lean)
    (root + /packages/verifier-conformance/VerifierConformance/Tooling/Conformance/Outputs.lean)
    (root + /packages/verifier-conformance/VerifierConformance/Tooling/Conformance/PossibleOutputs.lean)
    (root + /packages/verifier-conformance/VerifierConformance/Tooling/Conformance/Pass.lean)
    (root + /packages/verifier-conformance/VerifierConformance/Schema/Columns/Native.lean)
    (root + /packages/verifier-conformance/VerifierConformance/Tooling/Conformance/Native.lean)
    (root + /packages/verifier-conformance/VerifierConformance/Tooling/Conformance/Case.lean)
    (root + /packages/verifier-conformance/VerifierConformance/Queries/Preparation/Predict.lean)
    (root + /packages/verifier-conformance/VerifierConformance/Tooling/Conformance/Predict.lean)
    (fs.fileFilter (file: file.hasExt "py" || file.hasExt "json") (root + /judge))
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Programs/Scripts/Laws.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Tooling/Conformance/Laws.lean)
    (root + /conformance/requirements-3.51.0.json)
    (root + /conformance/regressions)
    (root + /conformance/synthetic-workload)
    (root + /conformance/upstream_proxy.tcl)
    (root + /conformance/upstream_external.tcl)
    (root + /conformance/upstream_bindings.tcl)
    (root + /nix/sqlite.nix)
    (root + /nix/flake.lock)
    (root + /build-support/conformance-native.nix)
  ] ++ map (name: root + "/conformance/${name}.py") [
    "model_assertions" "model_cases" "model_check" "resolve_mutants" "mutant_builds" "mutation_edits" "mutant_guards" "replay_tiers" "native_workers"
    "execution_profile" "native_limits" "native_acquisition"
    "native_storage"
    "refresh_corpus" "requirement_cases" "requirement_coverage"
    "authored_cases" "authored_cases_queries" "authored_boundaries" "authored_review" "authored_report"
    "authored_transactions" "transaction_evidence" "authored_resolution" "resolution_evidence"
    "authored_queries" "query_evidence" "query_mutants" "authored_query_sources" "authored_common_tables" "authored_views" "authored_query_source_set" "query_source_mutants" "authored_insert_queries" "insert_query_setups" "authored_renames" "rename_setups" "authored_column_drops" "authored_conditional_creation" "authored_group_values" "authored_expression_grouping" "conditional_creation_evidence" "group_value_evidence" "expression_grouping_evidence" "authored_permitted_results" "column_drop_setups" "column_drop_mutants" "authored_rebuilds" "authored_table_rebuild_set" "table_rebuild_evidence" "rebuild_mutants" "insert_query_mutants" "rename_mutants" "query_source_evidence" "authored_evidence" "authored_numbers" "number_evidence"
    "authored_writes" "write_evidence" "write_mutants"
    "number_mutants" "restriction_examples" "authored_obligations" "obligation_mutants" "obligation_evidence" "authored_row_writes" "row_write_evidence" "row_write_mutants" "authored_deletes" "delete_evidence" "delete_mutants" "authored_joins" "join_evidence" "join_mutants" "authored_using" "using_evidence" "using_mutants" "authored_right" "right_evidence" "right_mutants" "authored_merged" "merged_evidence" "merged_mutants" "authored_keys" "key_evidence" "key_mutants" "authored_aliases" "alias_evidence" "alias_mutants" "authored_upserts" "upsert_evidence" "upsert_mutants" "authored_algorithms" "algorithm_evidence" "algorithm_mutants" "authored_fromless" "fromless_evidence" "fromless_mutants" "authored_json" "json_evidence" "json_mutants" "authored_json_functions" "json_function_evidence" "json_function_mutants" "authored_json_each" "json_each_evidence" "json_each_mutants" "authored_default_writes" "default_write_evidence" "authored_clock" "clock_evidence" "clock_mutants" "authored_date_functions" "date_function_evidence" "date_function_mutants" "authored_date_modifiers" "date_modifier_evidence" "date_modifier_mutants" "authored_indexes" "index_evidence" "index_mutants" "authored_without_rowid" "without_rowid_evidence" "without_rowid_mutants" "authored_collations" "collation_evidence" "collation_mutants" "authored_checks" "check_evidence" "check_mutants" "authored_generated" "generated_evidence" "generated_mutants" "authored_strict" "strict_evidence" "strict_mutants" "authored_drops" "drop_evidence" "drop_mutants" "authored_text_functions" "text_function_evidence" "function_mutants" "authored_numeric_functions" "numeric_function_evidence" "numeric_function_mutants" "authored_json_edits" "json_edit_evidence" "json_edit_mutants" "authored_jsonb" "jsonb_evidence" "jsonb_mutants" "authored_aggregates" "aggregate_evidence" "aggregate_mutants" "authored_printf" "printf_evidence" "printf_mutants" "authored_subqueries" "subquery_evidence" "subquery_mutants" "authored_expression_forms" "expression_form_evidence" "expression_form_mutants" "authored_distinct_having" "distinct_having_evidence" "distinct_having_mutants" "authored_add_references" "add_reference_mutants" "authored_foreign_keys" "foreign_key_requirements" "foreign_key_evidence" "foreign_key_mutants" "authored_triggers" "trigger_requirements" "trigger_evidence" "trigger_mutants" "authored_possible_results" "possible_result_evidence" "possible_result_mutants" "authored_parameters" "authored_parameter_values" "authored_parameter_windows" "parameter_evidence" "parameter_mutants" "authored_compound" "authored_compound_subqueries" "compound_evidence" "compound_mutants" "authored_pragmas" "authored_pragma_checks" "authored_pragma_schema" "pragma_requirements" "pragma_evidence" "pragma_mutants" "authored_after_error" "after_error_evidence" "after_error_mutants" "counter_sql" "authored_counter_writes" "authored_counter_reads" "authored_counter_failures" "authored_counters" "counter_evidence" "authored_foreign_key_defaults" "authored_foreign_key_mapping" "authored_foreign_key_atoms" "foreign_key_atom_evidence" "counter_mutants"
    "upstream_selection" "upstream_catalog" "upstream_sampling" "upstream_profiles" "upstream_functions" "upstream_result_values"
    "corpus_shards" "corpus_workers" "corpus_evidence" "corpus_acquisition" "locked_corpora" "freeze_corpus" "freeze_validation" "freeze_profiles" "workload" "workload_inputs"
    "upstream_assertions"
    "native_bindings" "native_call_recording" "native_binding_types" "native_binding_validation"
    "native_observation"
    "upstream_bindings" "upstream_binding_policy" "upstream_display" "upstream_evidence"
    "upstream_helpers"
    "native_fixture" "import_fixture" "schema" "predict" "predict_render" "replay_support"
    "case_format" "native_connection" "native_library" "native_clock" "native_probe" "native_ordering" "query_window" "native_metadata" "native_record" "native_statements" "native_statement_end" "native_counters" "native_replay" "replay_scope" "profile_scope" "record_versions" "record_counters" "record_parser" "sql_text" "upstream_pilot" "upstream_fidelity" "corpus" "generated_program" "mutation_check" "state_machine" "regressions" "progress" "measure_coverage" "native_trace" "pipeline"
  ];
  # Frozen corpora and retained reports: large, rarely changed, read only by the frozen suite.
  frozenData = [
    (root + /conformance/corpus-v1)
    (root + /reports/20261001-adr5-c5-authored.json)
    (root + /reports/20261001-adr5-c5-authored-records.jsonl.gz)
    (root + /reports/20261006-grouped-immediate-transactions)
    (root + /conformance/corpus-v28)
    (root + /conformance/corpus-v27)
    (root + /conformance/corpus-v26)
    (root + /conformance/corpus-v25)
    (root + /conformance/corpus-v24)
    (root + /conformance/corpus-v23)
    (root + /conformance/corpus-v22)
    (root + /conformance/corpus-v21)
    (root + /conformance/corpus-v20)
    (root + /conformance/corpus-v19)
    (root + /conformance/corpus-v18)
    (root + /conformance/corpus-v17)
    (root + /conformance/corpus-v16)
    (root + /conformance/corpus-v15)
    (root + /conformance/corpus-v14)
    (root + /conformance/corpus-v13)
    (root + /conformance/corpus-v12)
    (root + /conformance/corpus-v11)
    (root + /conformance/corpus-v10)
    (root + /conformance/corpus-v9)
    (root + /conformance/corpus-v8)
    (root + /conformance/corpus-v7)
    (root + /conformance/corpus-v6)
    (root + /conformance/corpus-v5)
    (root + /conformance/corpus-v4)
    (root + /conformance/corpus-v3)
    (root + /conformance/corpus-v2)
  ];
  # The conformance modules that `conformance.corpus` imports to read a locked corpus.
  corpusModules = map (name: root + "/conformance/${name}.py") [
    "case_format" "corpus" "corpus_acquisition" "corpus_evidence" "corpus_shards" "corpus_workers" "replay_support"
    "execution_profile" "native_limits" "freeze_profiles" "freeze_validation" "model_assertions" "model_check"
    "native_acquisition" "native_binding_types" "native_binding_validation" "native_bindings"
    "native_call_recording" "native_clock" "native_connection" "native_library" "native_metadata"
    "native_observation" "native_record" "native_replay" "replay_scope" "profile_scope" "record_versions" "record_counters" "native_statements" "native_statement_end" "native_counters"
    "native_storage"
    "native_trace" "native_workers" "locked_corpora" "query_window" "record_parser" "sql_text"
    "upstream_binding_policy" "upstream_bindings" "upstream_catalog" "upstream_helpers"
    "upstream_profiles" "upstream_result_values" "upstream_sampling"
  ];
  # The authored corpora: the locked corpora whose manifest names the evidence that they cover.
  authoredCorpora = builtins.filter (path: (builtins.fromJSON (builtins.readFile (path + "/manifest.json"))) ? evidenceKind)
    lockedCorpora;
  modelTools = [ native.sqlite native.sqlite346 native.sqlite3534 ];
  # One suite took 1130 s of its 1200 s limit, so the
  # checker, proof-search and sampling tests were moved to `surfaceChecks`. The two then took 1039 s
  # and 939 s, and one run ended at the limit under shared load, so the tests are in three suites:
  # `surfaceChecks` (the check command, proof search, sampling), `surfaceS6` (the S6 tests, the
  # automatic checks and the SQL-file checks) and `surface` (the rest). The first full run after the
  # split took 817 s (377 tests), 398 s (15) and 591 s (59). The sums of the per-test times of the
  # earlier report predicted 692 s, 676 s and 608 s; the tests of `surfaceChecks` had been slowed by
  # parallel load then. Keep each suite below about 840 s, 70% of its limit. The SELECT tests of
  # ADR 0027 are in `surfaceSelect`: with them, `surfaceS6` took 959 s of its limit (98 tests).
  # The proof-cost tests are in `surfaceProofCost`: with them, `surface` took 982 s on main CI
  # (377 tests), and a pull request run ended at the limit. `surface_proof_cost_layers_test.py`
  # stays in `surface`: it imports `surface_layers_test.py`. On hosted macOS `surface` ended at its
  # limit after 135 of 348 tests (1155 s; 720 s for all of them locally), so the claim, execution,
  # migration and application tests are in `surfaceClaims` (366 s locally) and the rest stays in
  # `surface` (355 s).
  # Three support modules are test files of the `surface` suite: two of the checker tests, and the module
  # with the fixture-chain helper that the derived-column tests import.
  surfaceFixtures = import ./surface-fixtures.nix { inherit (pkgs) lib; inherit root; };
  surfaceSuite = name: suite name {
    # The example project: the surface tests elaborate its files and build it with Lake.
    inputs = surfaceFixtures name ++ [ (root + /tests/surface_support.py)
               (fs.difference (root + /examples/table-rebuild) (fs.maybeMissing (root + /examples/table-rebuild/.lake)))
               (root + /tests/two_state_support.py)
               (root + /tests/lean_server_support.py) (root + /tests/surface_editor_support.py)
               (root + /tests/proof_cost_support.py)
               (root + /tests/sql_file_support.py)
               (root + /tests/parser_object_symbols.py)
               (root + /tests/s6_check_support.py)
               (root + /tests/surface_automatic_editor_test.py)
               (root + /tests/shared_table_shape_test.py)
               (root + /tests/surface_replay_test.py) (root + /tests/surface_execution_test.py)
               (root + /tests/surface_assertion_examples_test.py)
               (fs.fileFilter (file: file.hasExt "nix") (root + /build-support)) ] ++ packageSources
             ++ frontend ++ [ claims ] ++ authoredCorpora ++ corpusModules;
    runtime = surfaceRoot;
    # The real Lean server reads the UTC zone file when its watchdog starts.
    environment.TZDIR = "${pkgs.tzdata}/share/zoneinfo";
    # The link test reads the dynamic dependencies and the symbols of the Lake outputs.
    tools = [ native.sqlite ] ++ (if pkgs.stdenv.hostPlatform.isLinux then [ pkgs.glibc.bin pkgs.binutils ] else [ pkgs.cctools ]);
  };
in {
  # Owner-approved provisional deployment pin; devops#47 will supply the matching deployment revision.
  observability = assert pkgs.clickhouse.version == "26.8.7.19-lts"; suite "observability" {
    inputs = [ (root + /build-support/observability-schema.sql) (root + /tests/observability_support.py) ];
    runtime = pkgs.emptyDirectory;
    environment.BELAY_TEST_CLICKHOUSE = "${pkgs.clickhouse}/bin/clickhouse";
    environment.BELAY_TEST_CLICKHOUSE_VERSION = pkgs.clickhouse.version;
    # The test server listens on 127.0.0.1; the macOS sandbox forbids that without this attribute (#333).
    environment.__darwinAllowLocalNetworking = true;
    # The server reads its zone files from TZDIR; the macOS sandbox forbids the system folder (#347).
    environment.TZDIR = "${pkgs.tzdata}/share/zoneinfo";
    timeout = 120;
  };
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
  # The parser library: all grammars in one process and, on Linux, the sanitizer job.
  # Its runtime root holds the built inputs, so a harness or model change reuses the result.
  parserLibrary = suite "parserLibrary" {
    inputs = map (name: root + "/tests/${name}.py") [ "parser_inputs" "parser_library_inputs" "parser_library_support" ]
      ++ [ (root + /parser/generated) ];
    runtime = parserLibrary;
  };
  surface = surfaceSuite "surface";
  surfaceClaims = surfaceSuite "surfaceClaims";
  surfaceChecks = surfaceSuite "surfaceChecks";
  surfaceS6 = surfaceSuite "surfaceS6";
  surfaceSelect = surfaceSuite "surfaceSelect";
  surfaceProofCost = surfaceSuite "surfaceProofCost";
  packages = suite "packages" {
    # tests/test_model_ownership.py compiles the model's own sources with the bare compiler.
    inputs = [ (fs.difference (fs.fileFilter (file: file.hasExt "lean") (root + /packages/belay-sqlite-model))
      (fs.maybeMissing (root + /packages/belay-sqlite-model/.lake))) ];
    runtime = packageRoot;
  };
  documentation = suite "documentation" {
    inputs = [ (root + /tools/__init__.py) (root + /tools/public_doc_inventory.py) (root + /tools/public_doc_coverage.py)
               (root + /tests/public_doc_inventory) ];
    runtime = documentationRoot;
  };
  theoremDependencies = suite "theoremDependencies" {
    inputs = [ (root + /tools/__init__.py)
      (fs.fileFilter (file: pkgs.lib.hasPrefix "theorem_dependenc" file.name
        && builtins.any file.hasExt [ "py" "html" "css" "js" "lean" ]) (root + /tools))
      (root + /tests/theorem_dependencies) (root + /tests/theorem_dependency_graph_test.js) ];
    runtime = pkgs.linkFarm "belay-test-lean" [ { name = "lean"; path = leanToolchain; } ];
    tools = [ pkgs.nodejs ];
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
