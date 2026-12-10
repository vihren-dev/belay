# Status: ADR 0036 Pre-Phase-3a — Prune Strictly Unreferenced Model Laws

Date: 2026-12-10.
State: DONE.
Task file: [20261210-adr36-prune-unreached-laws.task.md](20261210-adr36-prune-unreached-laws.task.md).
Governing ADR: [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md) (D6.3).
Base branch: `adr-0036-slice-2` (`e7014711`, stacked on PR #551 `d25e8064` / PR #540 `15600bb4`).
Pre-deletion Nix `declarationFingerprints` digest: `fd8572326811899ebe9ebe894828af8742d3d72a0aeac244f3497ec4e5110f83` (`14,881` declarations).
Pre-deletion Nix `unreachedModelLaws`: `3,244` total model theorems, `1,958` reached, `1,286` unreached (`401` named only in tests/docs, `15,878` unreached code lines).

## Relevant files

- Target modules: `packages/belay-sqlite-model/Belay/Sqlite/Model/**/*.lean`
- Specification & manifests: `docs/adr/adr-0036-concept-modules-and-encapsulation.md` (Owner Decision 15), `packages/belay-sqlite-model/lakefile.toml`, `packages/belay-sqlite-model/Belay/Sqlite/Model.lean`, `tests/concept_dag_ratchet.json`
- Documentation: `docs/development/lean-simplification-goal.md`

## Progress log

- 2026-12-10: Created pre-Phase-3a unreached-law pruning task and status files stacked on `adr-0036-slice-2` (`e7014711`) (`1075d066`); resolved all 4 Claude Code review findings (`20261210T091221Z-1075d066`: added Owner Decision 15 + Stage 2b to ADR 0036, added capability-group retention check, marked pre-deletion counts as local estimates, and added `just test-nix` + `just test-scheduled-checks`).

## Pruning result at parent `b500e13c`

The filter that protects suffix and specific leaf-name references in documentation, tactics and tests reduced the superseded local estimate of 552 candidates (200 modules, 48 whole files) to 326 candidates (125 modules, 23 whole files).
The change deletes 133 theorems, removes 9 whole modules and removes
theorems from 56 surviving modules. The root imports the surviving dependencies of the deleted modules.
All concept directories remain. The deletion removes the directory edge from
`Resolution` to `Schema.Triggers` from the cycle ratchet.

scc 3.7.0 counted 119,472 Lean code lines across packages and tests, down from
121,077. All 1,605 lines saved came from packages.

## Phase 3a starting baseline

Nix `declarationFingerprints` produced 14,747 rows. Its raw `digest.sha256` is
`0de7c4525252365bca22cc87a8d39f2675cc0888d7ad970a800f48647015a861`.
The 134-row decrease accounts for 133 theorems and one predicate.

Nix `publicDocumentation` reported `complete = true`. All 7,259 authored
entries have checked documentation, with zero ordinary, missing or unclassified
entries.

The Nix reachability report counts 3,111 model theorems, 1,956 reached and
1,155 unreached. It counts 401 named only in tests or documentation and
41,628 total theorem code lines, including 14,342 unreached lines.
Of the 326 candidates, 195 were retained and 131 were deleted. The pruning also
left `Connection.afterError_database` and `sqlStatesFrom_head` without consumers.
Only a historical reachability list named them outside the plans and review records.
Both were deleted. The unused predicate `NameResolution.single` was the last
declaration in `Queries.Preparation.ScopeLaws`, so that module was removed.

## Verification

All required end-of-task checks passed on the final revised tree (`6ad0fa31`, which passed Codex re-review `20261210T114230Z-6ad0fa31` with `No findings.`, `must=0, should=0`):

- `just test-full` (in `nix develop path:./nix`): `603` source checks + `publicDocumentation` (`7,259`/`7,259` checked, `0` gaps) + all `26` suites in Nix `testReports` passed (`1,588` tests, `0` failures/errors/skipped).
- `nix-build integrity/judge.nix -A verdict`: passed (`0` `DISAGREE` across all 61 numbered corpora + `synthetic-workload`).
- `just test-nix`: all `103` host Nix checks passed.
- `just test-scheduled-checks`: all `56` scheduled corpus-writer checks passed (`/nix/store/nxj6r2wpg09ik0777a6pxbk8vmn2p88x-belay-scheduled-check-reports`).
- Nix `declarationFingerprints` (`14,747` rows, digest `0de7c4525252365bca22cc87a8d39f2675cc0888d7ad970a800f48647015a861`), `unreachedModelLaws` (`3,111` total / `1,956` reached / `1,155` unreached), and `modelExamplesPackage` all built cleanly.

The host Nix source-identity fixture now includes the model examples package,
its configuration and a representative Lean module. The previous fixture failed
at setup when Nix selected the missing package. All 74 source-identity checks
passed. The full host Nix suite passed all 103 checks on retry.

The model import check now removes the exception for
`Schema.Dispatch.QueryFunctions`. The module has no remaining theorem.
The model suite passed all 90 tests with the stricter import check.

## The 195 candidates kept under owner decision 15

The bag and expression operator laws cover public operations.
The execution and preservation laws cover clock assignments, rollback, schema
changes, row-local atoms and projected keys. The pragma laws connect SQLite's
check results to database validity. These contracts retain their proof dependencies. ADR 0030 protects the CREATE INDEX
error rules. ADR 0019 protects unique catalog names across statements and scripts,
including the supporting catalog steps. The INSERT resolution theorem connects
`RowWidth` to each resolved row.

Two candidates are structure fields, `Resolved.LinkedRoot.plain` and
`CatalogTable.DropsCleanly.generated`. Other entries have source consumers that
a compiled proof graph can miss. For example, the mutually recursive expression
and resolver proofs use sibling laws by name. The axiom reports check
`Conformance.rollback` and `TableExtends.keysValid`. The DELETE tactic registers `inProjection` and uses the scalar and JSON fault
laws. Surface fixtures call the clock, counter and grouping laws through field
notation. The table includes each
retained candidate and uses names relative to `Belay.Sqlite.Model`.

| Module | Retained declarations |
| --- | --- |
| Bags.Algebra | `Bags.Bag.filter_product_left`, `Bags.Bag.filter_product_right` |
| Bags.Choice | `Bags.Bag.Sub.refl` |
| Bags.ChoiceSamples | `Bags.Bag.aggregate_sample`, `Bags.Bag.distinct_sample`, `Bags.Ranked.rank_sample` |
| Bags.NDOrder | `Bags.ND.certain_pure`, `Bags.ND.le_iff`, `Bags.ND.le_antisymm`, `Bags.ND.bind_of_apply` |
| Programs.Clock.ExprValueRules | `Resolved.Expr.eval_now`, `Resolved.Expr.eval_counter` |
| Programs.Clock.ScriptRunClock | `ClockFits.scriptClock` |
| Programs.Clock.SqlExecution | `ProfileExecutes.total`, `ProfileExecutes.result`, `SupportedSql.of_readsClock`, `ProfileExecutes.result_of_readsClock`, `ProfileExecutes.of_readsClock` |
| Programs.Scripts.Laws | `Conformance.body_rollback`, `Conformance.rollback` |
| Programs.Scripts.PlainDeleteCoverage | `PlainDeleteCoverage.inProjection` |
| Programs.Scripts.PreservationLaws | `runSqlFrom_extends`, `runSql_extends` |
| Programs.Scripts.ScriptRunSingleton | `runScriptAllFrom_eq` |
| Programs.Scripts.SqlLaws | `step_error_keeps`, `advance_schemaOnly` |
| Programs.Scripts.StatementDropColumn | `step_dropColumn_of_not_runs`, `step_dropColumn_ok` |
| Programs.Scripts.StatementQuiet | `Resolved.Statement.Quiet.readsClock`, `Resolved.Statement.Quiet.firstUnknown` |
| Programs.Scripts.StatementRewrite | `step_rewrite_of_keeps`, `step_rewrite_of_not_keeps`, `step_rewrite_ok` |
| Queries.Evaluation.CallSafety | `Resolved.CallSafety.callFault`, `Resolved.CallSafety.scalarFault`, `Resolved.CallSafety.jsonFault`, `Resolved.CallSafety.succeedsOk`, `Resolved.CallSafety.compareFault`, `Resolved.CallSafety.consFault`, `Resolved.CallSafety.filterSafe`, `Resolved.CallSafety.dateFault`, `Resolved.CallSafety.iifFault` |
| Queries.Evaluation.ExprEvalLaws | `Resolved.Expr.fault_subquery`, `Resolved.Expr.fault_inQuery` |
| Queries.Evaluation.ExprFault | `Resolved.EvalContext.plain_quiet` |
| Queries.Evaluation.ExprFaultRules | `Resolved.Expr.fault_column`, `Resolved.Expr.fault_literal`, `Resolved.Expr.fault_parameter`, `Resolved.Expr.fault_now`, `Resolved.Expr.fault_counter`, `Resolved.Expr.fault_aggregateValue`, `Resolved.Expr.fault_compare`, `Resolved.Expr.fault_and`, `Resolved.Expr.fault_or`, `Resolved.Expr.fault_isNull`, `Resolved.Expr.fault_arithmetic`, `Resolved.Expr.fault_cast`, `Resolved.Expr.fault_coalesce`, `Resolved.Expr.fault_json`, `Resolved.Expr.fault_date`, `Resolved.Expr.fault_inList`, `Resolved.Expr.fault_iif` |
| Queries.Evaluation.ExprValueRules | `Resolved.Expr.eval_cast`, `Resolved.Expr.eval_coalesce`, `Resolved.Expr.eval_json`, `Resolved.Expr.eval_date`, `Resolved.Expr.eval_inList`, `Resolved.Expr.eval_scalar`, `Resolved.truthy_isNull` |
| Queries.Evaluation.InIntegerProbe | `Resolved.compare_collation_free_integer`, `Resolved.comparisonOperands_integer_snd`, `Resolved.Comparison.apply_congr_compare`, `Resolved.compareValue_integer_collation_free`, `Resolved.compareValue_collation_free_integer`, `comparisonAffinity_comm` |
| Queries.Evaluation.JsonCallSafety | `Resolved.CallSafety.selected_ok`, `Resolved.CallSafety.valid_ok`, `Resolved.CallSafety.edit_ok`, `Resolved.CallSafety.remove_ok`, `Resolved.CallSafety.object_ok`, `Resolved.CallSafety.patch_ok`, `Resolved.CallSafety.pretty_ok`, `Resolved.CallSafety.position_ok`, `Resolved.CallSafety.arrow_ok`, `Resolved.CallSafety.jsonSucceeds` |
| Queries.Evaluation.JsonPathSafety | `Resolved.CallSafety.map_ok`, `Resolved.CallSafety.binaryExtract_ok` |
| Queries.Evaluation.NestedCheck | `Resolved.LinkedRoot.plain` |
| Queries.Preparation.SyntaxScope | `namesAliasIn_nil` |
| Queries.Select.DuplicateKeyGroupTerm | `GroupTermResolves.toIn`, `GroupTermResolvesIn.expression` |
| Queries.Select.ExprAnyLaws | `Resolved.Arguments.any_mono` |
| Queries.Select.OperandProjection | `resolveOperandTraced_drop` |
| Queries.Select.QueryAggregatesArms | `resolveGroupTerm_expression` |
| Queries.Select.ResolveReadsBelow | `resolveArguments_below`, `resolveCase_below` |
| Queries.Select.SyntaxReindexLaws | `Syntax.Expr.reindexList_id_aux` |
| Schema.Columns.PreservationLaws | `TableExtends.trans`, `DatabaseExtends.trans` |
| Schema.Columns.TableExtensionLaws | `TableExtends.rowids`, `TableExtends.oldValues` |
| Schema.Ddl.ColumnDropSpec | `CatalogTable.DropsCleanly.generated` |
| Schema.Ddl.DefinitionSpec | `resolveCreateIndex_missing`, `resolveCreateIndex_used` |
| Schema.Ddl.DropColumnAdmittedLaws | `Database.RowidsDistinct.dropColumn`, `Database.RowidsInRange.dropColumn`, `Database.RowsWide.dropColumn`, `Database.RowsStored.dropColumn`, `Database.RowsAliased.dropColumn`, `Database.NotNull.dropColumn` |
| Schema.Ddl.DropColumnOutcome | `DropOutcome.step` |
| Schema.Ddl.DropColumnValidLaws | `Database.TypesFit.dropColumn`, `Database.ChecksHold.dropColumn` |
| Schema.Ddl.DropPositionLaws | `Database.drop_rows` |
| Schema.Ddl.DropSpec | `resolveDropTable_step`, `resolveDropIndex_step`, `resolveDropView_step` |
| Schema.Ddl.NamesSpec | `resolveAddColumn_step`, `resolveStatement_namesUnique` |
| Schema.Ddl.OutlineDatabaseLaws | `Database.RowidsDistinct.of_outline`, `Database.RowidsInRange.of_outline`, `Database.RowsWide.of_outline`, `Database.RowsStored.of_outline`, `Database.RowsAliased.of_outline` |
| Schema.Ddl.RenameSpec | `RenameOutcome.step` |
| Schema.Ddl.StatementDropColumn | `step_dropColumn_of_runs` |
| Schema.Ddl.ViewDefinitionSpec | `resolveCreateView_step` |
| Schema.Dispatch.NamesSpecScript | `resolve_namesUnique` |
| Schema.Rows.CheckFailures | `CheckFailure.text_ne_ok` |
| Schema.Rows.ConstraintMessages | `Catalog.candidates_ne_nil` |
| Schema.Rows.FailingConstraintLaws | `SourceFailure.toError_not_constraint`, `failingConstraints_ne_nil` |
| Schema.Rows.FailingConstraints | `candidates_getD_ne_nil` |
| Schema.Rows.ForeignKeyPrepareLaws | `resolvePragma_tableKeyCheck_iff` |
| Schema.Rows.IntegrityCheckIndexes | `CatalogTable.of_mem_constraintKeys`, `CatalogTable.mem_constraintKeys_of_unique`, `CatalogTable.mem_constraintKeys_of_primary`, `Catalog.mem_checkedIndexes`, `Catalog.key_of_declared`, `Catalog.declared_of_key`, `Catalog.key_mem_uniqueKeys`, `CatalogTable.constraintIndex_of_entry`, `Catalog.checked_of_primary`, `Catalog.of_mem_uniqueKeys` |
| Schema.Rows.IntegrityCheckKeys | `keyCellsEqual_comm`, `keyEqual_comm`, `entryConflict_eq_keyEqual`, `Table.aliasKeyUnique` |
| Schema.Rows.IntegrityCheckLaws | `Table.checkFailures_eq_nil`, `Database.checkRows_ok_iff`, `Database.tableCheck_ok_iff`, `Database.check_ok_iff`, `Database.integrityCheck_ok_iff`, `Database.quickCheck_ok_iff` |
| Schema.Rows.IntegrityCheckRows | `Table.failuresFrom_eq_nil`, `columnFailure_eq_none`, `Table.cellFailures_eq_nil`, `Table.cellFailures_scan` |
| Schema.Rows.IntegrityCheckTables | `pairwise_imp_iff`, `pairwise_forall_iff`, `Table.NotNull.clean`, `Table.entryFollows_total`, `Table.conflicts_iff`, `Catalog.primary_mem_uniqueKeys`, `CatalogTable.alias_of_not_indexed` |
| Schema.Rows.RowCheckOrder | `LiteralData.findIdx?_split_eq_none_iff`, `LiteralData.find?_kinds_eq_none_iff`, `LiteralData.notNullFailures_eq_nil_iff`, `LiteralData.typeFailures_eq_nil_iff` |
| Schema.Rows.RowLocalSchema | `runStatement_createTable_rowLocal`, `runStatement_createView_rowLocal`, `runStatement_createTrigger_rowLocal`, `runStatement_createIndex_rowLocal` |
| Schema.Rows.RowLocalWrites | `runStatement_delete_rowLocal` |
| Schema.Rows.SchemaPreservationLaws | `TableExtends.projectPositions`, `TableExtends.keysValid` |
| Schema.Rows.TableFailure | `LiteralData.tableFailuresWith_eq_nil_iff_ordered`, `LiteralData.failingKeys_eq_nil_iff`, `LiteralData.tableFailuresWith_eq_nil_iff`, `LiteralData.firstFailureWith_isSome`, `LiteralData.firstFailure_eq_none_iff`, `LiteralData.firstFailure_isSome`, `LiteralData.rowFailure_eq_none` |
| Schema.Rows.UpdateFailure | `Catalog.rowCandidates_ne_nil`, `Catalog.updateReport_ne_nil` |
| Schema.Rows.WriteFailure | `LiteralData.insertFailure_isSome`, `LiteralData.checkedRow_failure`, `LiteralData.upsertRowFailure_isSome`, `LiteralData.upsertSteps_error` |
| Schema.Triggers.TriggerDefinitionSpec | `resolveCreateTrigger_step`, `resolveDropTrigger_step` |
| Schema.Writes.RowSpec | `fullCells_rowWidth`, `resolveInsert_rowWidth` |
| Tooling.Counterexamples.ForeignKeyCheckContinues | `filterMap_length_le_one`, `Database.foreignKeyCheckRows_isSome` |
