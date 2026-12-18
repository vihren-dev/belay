# Source inputs shared by the conformance and surface test suites.
{ root, fs, frontend }:
let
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
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Resolution/Scope/Resolved.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Calm/ExecutionError.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/Step.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Values/Scalar/LiteralData.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Query/Calm/RowChecks.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Mutation/Writes/LiteralData.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/State/StatementRun.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/WriteOutcome.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/InsertSelectRun.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/StatementStep.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/StatementReady.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/AdvanceRun.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/SqlAdvance.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/SupportedSql.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/State/Clock.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/SqlExecution.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/State/StatementOutput.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/State/ColumnOutput.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/StatementOutput.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/PossibleOutput.lean)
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
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Claims/SuccessfulBodyLaws.lean)
    (root + /packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Claims/ConformanceLaws.lean)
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
    "authored_queries" "query_evidence" "query_mutants" "authored_query_sources" "authored_common_tables" "authored_views" "authored_query_source_set" "query_source_mutants" "authored_insert_queries" "insert_query_setups" "authored_renames" "rename_setups" "authored_column_drops" "authored_conditional_creation" "authored_group_values" "authored_expression_grouping" "conditional_creation_evidence" "group_value_evidence" "expression_grouping_evidence" "authored_permitted_results" "permitted_result_evidence" "authored_nested_results" "nested_result_evidence" "authored_expression_results" "expression_result_evidence" "column_drop_setups" "column_drop_mutants" "authored_rebuilds" "authored_table_rebuild_set" "table_rebuild_evidence" "rebuild_mutants" "insert_query_mutants" "rename_mutants" "query_source_evidence" "authored_evidence" "authored_numbers" "number_evidence"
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
in {
  inherit claims lockedCorpora mutantInputs modelInputs frozenData corpusModules authoredCorpora;
}
