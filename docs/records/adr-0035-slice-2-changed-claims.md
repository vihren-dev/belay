# ADR 0035, slice 2: changed claims and capability groups

This record lists each claim that slice 2 of ADR 0035 changed, for owner decision 13. Range:
from change `zqkkwnqr` (the end of slice 1, exclusive) to change `zqtlrqlu`.
`conformance/corpus-v59/` and `reviews/` are ignored. Method: the whole tests/surface diff was
read by hand. For the packages, a script compared the statement (the text before the top-level
`:=`) of every declaration in each changed `.lean` file at both revisions, and then the hunks were
read. Prefixes: `B/` = `packages/belay/Belay/Sqlite/`, `M/` =
`packages/belay-sqlite-model/Belay/Sqlite/Model/`, `T/` = `tests/surface/`.

Notation: `listed(q)` = `query.permittedOn … = none`: the statement has no permitted sample. This
is true for a listable query, and also for a query that the meaning does not cover or whose
readiness is not `noneFails`. Thus `permittedOn … = none` shows that the query is listable only
when `coveredWith` is true and the readiness is `noneFails`. `notPermitted(o)` =
`o.isPermitted = false`. `check P` = `(query s one).check (fun result _ => P)
(ExecutionContext.initial db env)`.

Kind legend: restated (meaning) / weakened / strengthened / deleted / renamed / premise added /
generalized (an extra universally quantified parameter, same content). **[WEAKER]** marks a claim
that is now strictly weaker as a statement about SQLite or the model.

Sections 1 to 3 describe slice 2 before the D9 amendment. Section 4 records the amendment.
Sections 2 and 3 include the 2026-12-04 correction to M08 and the aggregate acceptance rows.

## 1. Changed claims of slice 2

### 1a. tests/surface

| File | Declaration | Old statement | New statement | Kind |
| --- | --- | --- | --- | --- |
| T/Queries/Tests/SuccessBalanceSuccess.lean | `balance_of_bounds` | `Holds (balance a) db` | `¬ Fails (balance a) db rfl ∧ ((balance a).outputOn db).any Output.endsRun = false` | **[WEAKER]** weakened. `Holds` is false at `.permitted` (`Output.returnsResult` is `False` there), so the result property is gone. `balance_ok` (`Succeeds`) keeps its statement. |
| T/Queries/Evaluation/SelectSumCases.lean | `sumCents_results` | under `safe : (centsSum index).fails … = false`: `(db.run (query sumCents …) env).returnsResult property ↔ property (orderedResult [[sum eval scan]])` | DELETED. Replaced by `sumCents_check`: under `never : sumOrderTest (centsOf scan index) = some .never`, `check (∃ arranged, arranged.Perm scan ∧ result = .ok [[sum … arranged]])` | **[WEAKER]** deleted and replaced. The iff becomes a one-sided check, the value is over some permutation, and the premise is stronger (`.never` vs no overflow in the stable order). |
| same | `sumCents_overflow` | premise `overflow : (centsSum index).fails … = true` | premise `always : sumOrderTest (centsOf scan index) = some .always` | **[WEAKER]** stronger premise. A ledger that overflows only in the stable order is no longer covered (it is now unmodeled). |
| same | `sumCents_claims` | `(Fails sumCents db ↔ fails = true) ∧ (Holds sumCents db ↔ fails = false) ∧ ¬ Empty sumCents db` | DELETED. Replaced by `sumCents_fails`: `always → Fails ∧ ¬ Holds ∧ ¬ Empty` | **[WEAKER]** both iffs and the `Holds` direction are lost. |
| same | `sumCents_resolved` | parameter `(env : Env)` | parameter `(counters : Counters)` | generalized / reparametrized (same content) |
| T/Queries/Evaluation/SelectSumInstances.lean | `example` smallLedger | `returnsResult (· = orderedResult [[30]]) ∧ ¬ Fails …` | moved to `SelectSumIntegerCases.lean` as `check (result = .ok [[.integer 30]])` | **[WEAKER]** the `¬ Fails` part is gone |
| same | `example` emptyLedger | `returnsResult (· = orderedResult [[.null]]) ∧ ¬ Empty …` | `check (result = .ok [[.null]])` | **[WEAKER]** the `¬ Empty` part is gone |
| same | `example` cancelLedger | `Fails sumCents cancelLedger` | `sumOrderTest … = some .sometimes`, and `(cancelLedger.run sumCents).value.isNone ∧ outputs.map endsRun = [true]` (unmodeled) | **[WEAKER]** the `Fails` claim is lost. The statement is now unmodeled (ADR D6, kind i). |
| same | `example` bigLedger | `Fails ∧ ¬ Holds ∧ ¬ Empty` | same conclusion, via `sumCents_fails` | proof only |
| T/Queries/Evaluation/SelectSumIntegerCases.lean (moved from SelectSumInstances) | `integer_cents` | premise `fits : ∀ k, fitsInt64Range (… .take k).sum = true`; conclusion `(db.run …).returnsResult (· = orderedResult [[if … null else sum]])` | premise `never : sumOrderTest (centsOf …) = some .never`; conclusion `check (result = .ok [[…]])` | **[WEAKER]** restated on the meaning, with a different premise (`never` is over all orders and `fits` was over prefixes of the stable order) and a one-sided check |
| T/Queries/Tests/SelectGroupCases.lean | `customer_counts`, `large_counts` | `(db.run … env).returnsLists (KeyCounts …)` | `check (∃ rows, result = .ok rows ∧ KeyCounts … rows)` | restated (meaning). Content is equivalent for a listed result (the iff bridge needs `notPermitted`). Formally weaker: the `returnsLists` sample/permutation law is now one-sided. |
| same | `counts_witness` | `mixed.run … returnsResult (· = orderedResult [[acme,2],[zeta,1]])` (plus a byLarge part) | `(env) check (result = .ok [[acme,2],[zeta,1]] ∨ result = .ok [[ACME,2],[zeta,1]])`. The byLarge part is unchanged. | **[WEAKER]** a disjunction of two group rows |
| same | `keyCounts_of_mem` | premise `result ∈ (countQuery …).possibleResults …` | DELETED. Replaced by `keyCounts_of_meaning` (premise `meaningOn … (Bag.ofList rows) result`) | restated (meaning) |
| same | `countQuery_fails` | `(countQuery …).fails … = false` | DELETED. Replaced by `countQuery_noOverflow` (`overflowOutcome … = some false`) | renamed/restated |
| T/Queries/Tests/SelectGroupChoices.lean (moved from SelectGroupSupport) | `uniqueRecords_grouped` | over `EvalContext.bound []`, filter+map | generalized over `context` and `certificate : BlockCertificate`, filterMap form | generalized |
| T/Queries/Tests/SelectHavingCases.lean, SelectAutoCases.lean, SelectProcedureCases.lean | `repeat_customers` (3 copies) | `returnsLists fun result => result.Perm ((groups … scan).filter (1 < len)).map [(group.headD []).getD 1 .null, count])` (HavingCases: `returnsLists (KeptCounts …)`) | `check (∃ rows, result = .ok rows ∧ KeptCounts (·.getD 1 .null) .nocase 1 (db.scanAt 0) rows)` | **[WEAKER]** in SelectAutoCases and SelectProcedureCases: restated on the meaning, and the customer is from SOME row of the group, not the first row. In SelectHavingCases the old claim already permitted each row of the group through `KeptCounts`; there only the observation changes, from `returnsLists` to `check`. `sql_auto` now needs the hint `keptCounts_of_meaning`. |
| T/Queries/Tests/SelectHavingCases.lean | `KeptCounts` (def) | filter + map | filterMap | equivalent |
| same | `keptCounts_of_mem` | premise `result ∈ possibleResults` | DELETED. Replaced by `keptCounts_of_meaning` (+ new `keptChoice`) | restated (meaning) |
| T/Queries/Tests/SelectHavingWitness.lean (moved from SelectHavingCases) | `repeat_witness` | `mixed.run … returnsBag [[acme,2]]` | `(env) check (result = .ok [[acme,2]] ∨ result = .ok [[ACME,2]])` | **[WEAKER]** |
| same | `null_having_contrast` | `returnsResult (· = [])` | `(env) check (result = .ok [])` | restated (one-sided check, any env) |
| same | `group_row_claim` | `returnsResult (· = [])` | `(env) check (result = .ok [] ∨ result = .ok [[2]])` | **[WEAKER]** |
| T/Queries/Tests/SelectExtremumCases.lean | `min_amount` | `returnsLists fun result => ∃ least, result = [[least]] ∧ …` | `check (∃ rows, result = .ok rows ∧ ∃ least, rows = [[least]] ∧ …)` | restated (same body) |
| same | `joined_customers` | `returnsLists (match ordersRows db with [] => [[null]] \| first :: rest => text in scan order)` | `check (∃ rows, … ∃ arranged, arranged.Perm (ordersRows db) ∧ rows = [[match arranged …]])` | **[WEAKER]** `group_concat` order is any permutation |
| T/Queries/Tests/SelectDecidingRow.lean (moved from SelectExtremumCases) | `deciding_row_contrast` | `mixed.run … returnsBag [[ACME,5],[zeta,7]]` | `(env) check (∃ rows, … ∃ customer ∈ [acme, ACME], rows.Perm [[customer,5],[zeta,7]])` | **[WEAKER]** (new `deciding_row_witness` added) |
| T/Queries/Tests/SelectCountCases.lean | `grouped_empty` | `returnsLists (· = [])` | `check (result = .ok [])` | restated |
| T/Queries/Tests/SelectNullAggregateCases.lean | `empty_aggregates`, `null_customers`, instance example | `returnsLists (· = [[…]])` | `check (result = .ok [[…]])` | restated |
| same | `nullable_found` | `db.raw.catalog.findTable "orders" = some (0, nullableShape)` | DELETED. Replaced by `nullable_scan` (`db.scanAt 0 = nullableRows db`) | helper replaced |
| T/Queries/Evaluation/ClaimsGroupValues.lean | `max_row`, `last_call_decides`, `associated_column`, `first_row` | `outputs = [Output.bag …]` | `outputs = [permittedBag …]` (`.permitted (Bags.Ranked.canon [Bag.ofList rows])`) | **[WEAKER]** The claim is now about the model's sample only. It no longer says SQLite gives that row. `no_deciding_call` is unchanged. |
| T/Queries/Tests/ClaimsExpressionGrouping.lean | `numbers_of_a_term` | first output `Output.ranked [[a,2],[b,2]]` | `.permitted (canon [Bag.ofList …])` | **[WEAKER]** sample only |
| T/Queries/Tests/SelectRunObservations.lean | `bridge_instance` | over all `db` | new premise `(schema : db.HasCatalog sample)` | **[WEAKER]** premise added (narrower domain) |
| T/Queries/Tests/SelectExecutionRules.lean | `calm_table` | `noOverflow : query.fails … = false`, `distinct : distinctCertain … = true` | `overflowOutcome … = some false`, `distinctRecordsCertain … = true`, + `listed : permittedOn 0 … = none` | **[WEAKER]** premise added and changed |
| T/Schema/Tests/ReplacedGeneralSend.lean | `check_send_single_of_step` | — | + `(listed : ∀ result, actual ≠ .permitted result)` | **[WEAKER]** premise added |
| T/Programs/Tests/AddCustomerQueries.lean | `AddCustomerSite` (structure) | — | + field `selectListed : ∀ env, (runScriptStep … selectStatement []).output.isPermitted = false` | premise added (via the site) to `addCustomer_adds` (AddCustomerClaims) and `addCustomer_adds_by_sql_run`, `_by_rules`, `_triple` (S6AutoAddCustomer). The instance (AddCustomerInstances, +1 line) supplies it. |
| T/Programs/Automation/S6AutoKindRuleCases.lean | `choice_case_supplies_selection` | `SendReached`/`OutputChoice` without predicate | `∀ permits`, `Sql.SendReached permits`, `OutputChoice permits` | generalized |
| T/Programs/Reasoning/ExecutionBranches.lean | `repeated_choices`, `empty_choices` | `OutputChoice o s ↔ …` | `∀ permits, OutputChoice permits o s ↔ …` (same right side) | generalized |
| T/Schema/Tests/RowWriteSendClaims.lean, SourceWriteClaims.lean | `choice_write`, `selected_rows` (private) | — | `{permits}` | generalized |
| T/Programs/Reasoning/MigrationFrameBoundaries.lean | `constant_branch` (private) | premise over `OutputChoice o s` | over `OutputChoice (runScriptPermits …) o s` | generalized |
| T/Programs/Reasoning/S6Wp.lean | `check` (def), `check_and` | — | + arm `.permitted _ => ∀ rows, runScriptPermits … rows → …`; `checkDecidable` is classical at `.permitted` | extended |
| T/Queries/Tests/SelectSourceCases.lean | `malformed_unmodeled` | proof term changed | — | proof only |

Unchanged statements whose proofs changed: `distinct_customers` (still `returnsLists`),
`no_deciding_call`, `balance_ok`, `missing_table_check`, `unmodeled_stop`, `count_rows`,
`count_customers`, `customer_present` (now `Run.check_query_of_returnsResult`), and the
Select*Support / *Cases files that only re-supply `overflowOutcome_of_sumFree` and
`permittedOn_of_plain`.

### 1b. packages/belay (public)

| File | Declaration | Old | New | Kind |
| --- | --- | --- | --- | --- |
| B/Programs/Claims/SelectResultBridge.lean | `Run.returnsResult_query_iff` | iff for each SELECT script | + `(listed : (runScriptStep …).output.isPermitted = false)` | **[WEAKER]** premise added. The direction without a premise is the new `Run.check_query_of_returnsResult`. |
| same | `check_query_returnsResult_iff` | — | + `listed` (same) | **[WEAKER]** premise added |
| same | `OutputChoice.forall_queryResult_iff` | — | + `{permits}` | generalized |
| B/Programs/Claims/SelectErrorBridge.lean | `OutputChoice.forall_queryError_iff` | shape: rows / error / oneOf≥2 | + `{permits}`; shape also allows `.permitted sample` | generalized and strengthened (one more case) |
| B/Programs/Claims/SingleStatementChecks.lean | `mem_selectedValues` | — | + `{permits}` + `(listed : output.isPermitted = false)` | **[WEAKER]** premise added |
| same | `not_error_of_single`, `check_single_of_statement` | — | `permits` / `runScriptPermits` | generalized |
| B/Programs/Claims/SingleStatementObservations.lean | `sendStatements_single_observations` | — | + `(samePermits : ∀ result, runScriptPermits … first … result ↔ runScriptPermits … second … result)` | **[WEAKER]** premise added (ADR D13 iii) |
| same | `sendStatements_single_branch` | — | `OutputChoice (runScriptPermits …)` | restated (relation carries predicate) |
| B/Programs/StatementRunLaws/DerivedColumnQueries.lean | `translatesAt_of_outputs` | — | + premise `permits` (the permits predicates of original and replacement agree for every migrated connection) | **[WEAKER]** premise added (S10) |
| B/Programs/Scripts/KindRuleSend.lean | `Sql.sendReached_single` | `plain : ∀ results, output ≠ .oneOf results` | + `(listed : ∀ result, output ≠ .permitted result)` | **[WEAKER]** premise added |
| same | `Sql.SendReached` (def), `sendReached_each`, `check_send_of_rule` | — | + `permits` / `runScriptPermits` | generalized |
| B/Programs/Claims/ExecutionBranches.lean | `OutputChoice` (def), `Sql.Branch` | 2 cases | + `permits` arg; new disjunct `.permitted _ => ∃ result, permits result ∧ selected = .rows result` | changed definition. Every program law now quantifies over all permitted results (D9 rule p2). |
| same | `OutputChoice.actual`, `.rows`, `Sql.Branch.continued_own` | — | + `permits` | generalized |
| B/Programs/Claims/ExecutionStep.lean | `OutputChoice.forall_iff`, `OutputChoice.Checked`, `Sql.check_continued`, `Sql.check_exec` | — | + `permits` arm | restated (one more arm) |
| same | `OutputChoice.decidableChecked`, `Sql.decidableCheck` | computable instances | `noncomputable`, classical at `.permitted` | **[WEAKER]** `decide` no longer closes a check through a `.permitted` step; `Sql.checkWithoutPermitted` is the compiled check |
| B/Programs/Scripts/Success.lean | `Sql.ExecutionSucceeds`, `Sql.SucceedsFrom`, `succeedsFrom_continued` | — | + `permits` arg | restated |
| same | `decidableExecutionSucceeds`, `decidableSucceedsFrom` | computable | `noncomputable` | **[WEAKER]** as above |
| B/Programs/Reasoning/MigrationPattern.lean | `Domain.decidable` | computable | `noncomputable` | **[WEAKER]** as above |
| B/Programs/Claims/ReadStepRule.lean | `Sql.check_single_select`, `check_query_select`, `check_send_select` | `reached` over `OutputChoice o s` | over `OutputChoice (runScriptPermits …) o s` | restated (more obligations) |
| B/Programs/Reasoning/SqlFrames.lean, Scripts/ExecutionBranchLaws.lean | `Sql.Frame.exec`, `Sql.branch_continued_iff`, `Sql.branch_continued_executions_iff` | — | `runScriptPermits` | restated |
| B/Programs/Claims/SendStatementsInvariant.lean, SendStatementsSuccess.lean, Reasoning/ExecutionViewBind.lean | `OutputChoice.not_error`, `Sql.executionSucceeds_congr`, `choice_continues` | — | + `permits` | generalized |
| B/Programs/Claims/SelectOverflow.lean | `Run.query_overflow_calmTable` | `overflow : query.fails … = true`, `distinct : distinctCertain … = true` | `overflow : overflowOutcome … = some true` (each arrangement overflows); DISTINCT premise removed | **[WEAKER]** stronger overflow premise (every order). One premise is removed. |
| B/Tooling/Counterexamples/SelectCalmExecution.lean | `Run.query_returnsResult_calmTable` | `fails = false`, `distinctCertain = true` | `overflowOutcome = some false`, + `listed : permittedOn 0 … = none`; DISTINCT premise dropped | **[WEAKER]** premise added/changed |
| same | `Run.query_returnsResult_calm`, `Run.query_returnsResult_faultless` | `fails = false`, `distinct : distinctCertain = true` | `overflowOutcome = some false`, `settled : (coveredWith … \|\| distinctRecordsCertain …) = true`, + `listed` | **[WEAKER]** premise added. `distinctRecordsCertain` also compares sort values, so it is stricter than `distinctCertain`. |
| B/Tooling/Counterexamples/SelectCatalogExecution.lean, SelectCatalogCheck.lean | `Run.query_returns_catalog_rows`, `Sql.check_query_catalog_rows(_at)` | `fails = false`, `distinctCertain = true` | `overflowOutcome = some false`, `listed`; DISTINCT premise dropped | **[WEAKER]** premise added |
| B/Tooling/Counterexamples/SelectExecution.lean | `Run.send_returnsResult_select`, `Run.query_returnsResult_select` | — | + `listed : permittedOn value … = none` | **[WEAKER]** premise added |
| B/Programs/StatementRunLaws/SelectExecution.lean | `Run.send_unready` | unready: `subqueriesPlain = false ∨ source.fault = .may ∨ run.fault = .may` | `… ∨ readinessWith … = .refused ∨ (coveredWith = false ∧ refusesDistinct … = true)` | restated (new readiness) |
| same | `Run.send_mustFail` | `fails = true` | `overflowOutcome = some true` | **[WEAKER]** stronger premise |
| B/Tooling/Counterexamples/QueryBridge.lean | `Holds.iff_query`, `Empty.iff_query` | condition `… fault ≠ .may` | + `listed`; condition `readinessWith … ≠ .refused ∧ (coveredWith \|\| distinctSettled) = true` | **[WEAKER]** premise added (S04/S05 bridge) |
| same | `Fails.iff_query` | `… fault ≠ .may ∧ …` | `readinessWith ≠ .refused ∧ (coveredWith \|\| !refusesDistinct)` | restated |
| B/Programs/Claims/ProgramQueries.lean | `queryResult` (def) | 5 arms | `.permitted result => .ok (sampleRows result)` | extended. A program reads the sample. |
| B/Programs/Claims/SqlDocObservation.lean | `Failure`, `Failure.message` | — | + `textNotListed` | extended. A text expectation fails at `.permitted`. |
| B/Tooling/Counterexamples/CheckScreen.lean | `compileScreen` | — | renamed `compileScreens`; `screenBody` uses `outcomeTerm` (three-valued) | renamed + changed |
| B/Tooling/Counterexamples/CounterexampleWitness.lean | `contradictAt` (private) | `decideCertified (mkNot …)` | `conclusionRefuted` / `premiseCertified` | changed tooling |
| B/Programs/Claims/CompileSelect.lean, RunResults.lean, Reasoning/ExecutionDeterministic.lean, Scripts/DbDiagnostics.lean, Frontend/Embedding/SqlOrderWarnings.lean | `selectStep` (private), `Run.returnsResult.mono`, `Output.choosesResults` (`.permitted` counts as choosing), `outputDiagnostics`, `permittedResults?` | — | `.permitted` arms only | extended |

Deleted with no public replacement in packages/belay: none found. `Sql.check_query_permitted` was
both added and removed inside slice 2 (it was never pre-existing). Its successor is
`Sql.check_query_meaning` / `check_query_permitted_iff`.

### 1c. packages/belay-sqlite-model

Claims about results, outputs, `described`, `Holds`, `Succeeds` and `runStatement`.

| File | Declaration | Old | New | Kind |
| --- | --- | --- | --- | --- |
| M/Shared/Execution/Output.lean | `Output` (inductive) | 5 constructors | + `permitted (result : Bags.Ranked (List Value))` | extended (D9) |
| M/Programs/Claims/QueryOutputs.lean | `Output.returnsResult`, `returnsError`, `hasRows`, `hasNoRows` | — | `.permitted _ => False` / `false` | **[WEAKER]** at `.permitted`: `Holds`, `Empty`, `returnsLists` and `holdsSince … hasRows` cannot be proved for a non-listable query |
| M/Programs/Claims/OutputPermits.lean | `Output.Permits` | — | `.permitted result, list => result.arrange list` | extended |
| same | `Output.Equivalent` (def) | `first = second ∨ …` | `(first = second ∧ first.isPermitted = false) ∨ …` | **[WEAKER]** not reflexive at `.permitted` |
| M/Programs/Claims/OutputPermitsLaws.lean | `Output.equivalent_equivalence` | `Equivalence Output.Equivalent` | DELETED. Replaced by `Output.Equivalent.refl` (premise `notPermitted`), `.symm`, `.trans`, `Output.not_equivalent_permitted` | **[WEAKER]** reflexivity needs a premise |
| same | `Output.Equivalent.of_eq` | `first = second → Equivalent` | + `(listed : first.isPermitted = false)` | **[WEAKER]** premise added |
| M/Schema/Dispatch/QueryOutputFacts.lean → M/Schema/Dispatch/QueryReadiness.lean | `Resolved.Query.described` | `subqueriesPlain && runOn.all (source.fault != .may && run.fault != .may)` | moved; `= readyWith …`: `subqueriesPlain && runOn.all (readinessWith ≠ .refused && (coveredWith \|\| !refusesDistinct))`, + optional `initial` | restated. More statements are described (an uncertain DISTINCT in a covered block). Fewer are described where the overflow depends on the order (`readinessWith = .refused`). Source faults are never `.must` (`Resolved.Query.source_fault_ne_must`), so `!= .may` vs `== .none` is equal. |
| M/Schema/Dispatch/SelectExecutionRule.lean | `Connection.SelectReady` (structure) | fields `sourceCertain`, `faultless`, `noOverflow`, `distinct`, `mismatch` | fields `readiness = .noneFails`, `settled` (covered or `distinctRecordsCertain`), … | restated |
| M/Schema/Dispatch/SelectRunRule.lean, M/Programs/StatementRunLaws/SelectCalmRule.lean | `Connection.SelectReady.of_phases`, `.of_faultless`, `.of_calm` | `fails = false`, `distinctCertain = true` | `overflowOutcome = some false`, `settled : (coveredWith \|\| distinctRecordsCertain) = true` | **[WEAKER]** for a statement outside the meaning: `distinctRecordsCertain` is stricter |
| M/Programs/Claims/SelectExecutionRule.lean | `resolvedStepOutput_select`, `_select_unordered` | — | + `listed : permittedOn … = none` | **[WEAKER]** premise added |
| same | `resolvedStepOutput_select_unready` | `subqueriesPlain = false ∨ source.fault = .may ∨ run.fault = .may` | readiness refused ∨ (not covered ∧ refusesDistinct) | restated |
| M/Programs/Claims/SelectFailureRule.lean, StatementRunLaws/SelectOverflowRule.lean | `resolvedStepOutput_select_mustFail`, `resolvedStepOutput_select_overflow` | `fails = true` (+ `distinctCertain`) | `overflowOutcome = some true` (+ `settled`) | **[WEAKER]** stronger premise |
| M/Programs/StatementRunLaws/SelectCalmRule.lean | `resolvedStepOutput_calm_unordered` | `fails = false`, `distinctCertain` | `overflowOutcome = some false`, `settled`, + `listed` | **[WEAKER]** premise added |
| same | `resolvedStepOutput_not_isError_of_faultless` | premise `distinct : distinctCertain = true` | premise removed | strengthened |
| M/Programs/StatementRunLaws/SelectTableOutput.lean | `resolvedStepOutput_calm_scan` | `fails = false`, `distinctCertain = true` | `overflowOutcome = some false`, `listed` | **[WEAKER]** premise added |
| M/Programs/StatementRunLaws/QueryStatementOutput.lean, M/Tooling/Counterexamples/QueryStatementOutput.lean | `resolvedStepOutput_query_isError`, `_query_hasRows`, `_query_hasNoRows` | `fault ≠ .may` conditions | readiness/settled conditions, hasRows/hasNoRows + `listed` | **[WEAKER]** premise added (hasRows/hasNoRows); isError restated |
| M/Tooling/Counterexamples/QueryOutputRows.lean, M/Programs/Claims/QueryOutputCases.lean | `Resolved.Query.outputOn_hasRows`, `outputOn_hasNoRows`, `outputOn_clean` | — | + `listed` | **[WEAKER]** premise added |
| M/Tooling/Counterexamples/TwoStateQuerySteps.lean | `resolvedStepOutput_query_hasRows_of_clean_from` | `sourceClean : source.fault = .none` | + `ready`, `settled`, `listed` | **[WEAKER]** premise added |
| M/Programs/Scripts/SelectOutputShape.lean | `Output.ofStep_query_shape`, `runScriptStep_select_output` | rows ∨ error ∨ oneOf ∨ … | + `∨ ∃ sample, … = .permitted sample` | **[WEAKER]** one more disjunct |
| M/Queries/Evaluation/QueryResults.lean | `Query.distinctCertain` | equal output rows identical | DELETED. Replaced by `Query.distinctRecordsCertain` (records incl. sort values, `classesSingle`) | renamed + stricter test |
| same | `records`, `Query.uniqueRecords`, `Query.results`, `Query.groupContext`, `Query.groupRecord`, `Query.keepsGroup` | — | + optional `certificate`/`choice` (default = old behaviour) | generalized |
| M/Queries/Evaluation/QueryRun.lean | `Query.fails`, `Query.run`, `Query.compoundRun` | — | + optional `certificate`; `run.fault` no longer includes the DISTINCT test | generalized / restated |
| M/Queries/Evaluation/QueryEval.lean | `Aggregate.eval`, `Aggregate.fails` | — | + optional `choice : CallChoice` | generalized |
| M/Queries/Evaluation/QueryPlainLaws.lean | `Query.run_of_faultless`, `Query.run_quiet` | premise `distinctCertain = true` | premise removed | strengthened |
| M/Queries/Evaluation/SelectRunRule.lean | `Query.run_clean_iff`, `Query.run_single` | condition includes `distinctCertain` | condition without it | restated (fault no longer reads DISTINCT) |
| M/Queries/Evaluation/SelectAggregateRules.lean | `Query.keepsGroup_of_having` | `keepsGroup context = fun group => …` | stated per `group` and `choice` | generalized |
| M/Schema/Dispatch/SelectSubqueryRules.lean | `Query.subqueryRun_clean`, `subqueryRun_of_faultless` | `distinctCertain` | `distinctRecordsCertain` | **[WEAKER]** at slice 2 end. On 2026-12-04 issue 524 restored the row premise. The record test enters the flags described in section 3. |
| M/Programs/StatementRunLaws/CertifiedQueryOutputs.lean | `Resolved.Query.simpleTable_checks` | six checks of the simple query have known results, the last one `query.possibleOn 0 {} parameters db [] = some [canon [Bag.ofList (query.results …)]]` | the same six checks and a seventh: `query.permittedOn 0 {} parameters db [] = none` | strengthened (conjunct added) |

judge/claims.json: only adds `corpus-v59` (15 `mustAgree` cases `permitted-*`, forbidden
DISAGREE/HARNESS_ERROR). No existing entry is changed or removed.

### Claims that are now strictly weaker (summary list)

`balance_of_bounds`; `sumCents_results`→`sumCents_check`; `sumCents_overflow`;
`sumCents_claims`→`sumCents_fails`; the smallLedger, emptyLedger and cancelLedger examples;
`integer_cents`; `repeat_customers` (3 copies); `counts_witness`; `repeat_witness`;
`group_row_claim`; `joined_customers`; `deciding_row_contrast`; `max_row`, `last_call_decides`,
`associated_column`, `first_row`, `numbers_of_a_term` (sample only); `bridge_instance`;
`calm_table`; `check_send_single_of_step`; the `addCustomer_*` family (via `selectListed`);
`Run.returnsResult_query_iff`, `check_query_returnsResult_iff`, `mem_selectedValues`,
`sendReached_single`, `sendStatements_single_observations`, `translatesAt_of_outputs`,
`Run.query_overflow_calmTable`, `Run.send_mustFail`,
`Run.query_returnsResult_{calm,calmTable,faultless,select}`, `Run.send_returnsResult_select`,
`Run.query_returns_catalog_rows`, `Sql.check_query_catalog_rows(_at)`, `Holds.iff_query`,
`Empty.iff_query`; the model laws marked [WEAKER] in 1c; `Output.Equivalent` (no reflexivity at
`.permitted`); the decision instances now noncomputable.

## 2. Capability groups (scoring rule: any partial loss, stronger premise or weaker conclusion = 0)

| Group | Verdict | Evidence |
| --- | --- | --- |
| M07 aggregation/grouping/DISTINCT/HAVING/order/LIMIT | **(c) loses/weakens** | Order-reading aggregates (`group_concat`, JSON group aggs), `min`/`max` over equal values and the group row now give `.permitted`. The claims are restated over the meaning and are weaker: `repeat_customers`, `counts_witness`, `repeat_witness`, `group_row_claim`, `joined_customers`, `deciding_row_contrast`, ClaimsGroupValues ×4, `numbers_of_a_term`. A `sum` whose overflow depends on the order is now unmodeled: cancelLedger `Fails` is lost, and `sumCents_claims` iffs are lost. Gains: DISTINCT over equal rows that differ is described in a covered block (semantic-subset.md), corpus-v59. |
| M08 subqueries/derived/CTE/views | **(c) loses for order readers** | The subquery run law with `distinctRowsCertain` gives the rows, fault and all three certainty flags. EXISTS keeps the row test, as does IN with no limit and zero offset. A scalar subquery, a windowed IN or a derived source can lose certainty when equal output rows have different sort keys. LIMIT 0 keeps no record. The three previously checked fixtures (SelectDerivedSupport, SelectSubquerySupport and SuccessBalanceSubqueries) keep their statements. The effect on other existing claims and corpus cases is unverified. |
| M10 JSON | **(c) weakens (by construction); evidence of tests intact** | `json_group_array`/`json_group_object` over rows in different orders now give `.permitted` (semantic-subset.md, corpus-v59 `permitted-json-group-array`). No JSON test statement changed in the diff, so existing JSON claims still check. Not verified: whether older conformance corpora with JSON group aggregates still give `.rows`. The agreement of those cases is not verified here. |
| S03 programs | **(c)** | `Run.returnsResult_query_iff`, `check_query_returnsResult_iff` gain `notPermitted`; `mem_selectedValues`, `sendReached_single` gain premises; `Sql.decidableCheck`/`decidableSucceedsFrom` noncomputable; `queryResult` reads only the sample of `.permitted`. `customer_present` moved to the premise-free direction `Run.check_query_of_returnsResult`. |
| S04 claims over every database | **(c)** | `Holds`/`Empty` are false at `.permitted` (`Output.returnsResult`): `balance_of_bounds` weakened, `sumCents_claims` iffs lost, `Holds.iff_query`/`Empty.iff_query` gain `listed`, `bridge_instance` gains a catalog premise. `Succeeds` is restated over `runScriptPermits` (`balance_ok` unchanged). |
| S05 counterexamples | **(c) or unknown** | `#sql_check` screen is three-valued: it cannot decide a run with `.permitted` and reports "undecided" (CheckPermittedScreen.lean). The `Run.query_returnsResult_*`, `QueryBridge` and `check_query_catalog_rows` laws gain `listed`. `compileScreen` is renamed `compileScreens`. Replay `outputJson` gets a `permitted` arm. Old screen/search tests still pass, with no removed expectations found (CounterexampleSearch changes only a match arm). Not analysed: whether any refutation that worked before is now undecided. |
| S06 complete-execution equivalence | **(c)** | `Sql.Branch`/`OutputChoice` now range over `runScriptPermits` results (a definition change of the relation all equivalences use). `decide` no longer closes checks through `.permitted` (PermittedOutputs.lean). The existing S6 tests (`repeated_choices`, `empty_choices`, ExecutionViewChoices) are only generalized over `permits`, so their content is intact. The group loses under D13 (iii) because `sendStatements_single_observations` needs `samePermits`. |
| S07 fresh-run claims | **(c) by rule; tests intact** | `Output.hasRows`/`hasNoRows` are false at `.permitted`, so `holdsSince … hasRows` on a non-listable query cannot be proved. `outputOn_hasRows`/`resolvedStepOutput_query_hasRows*` gain `listed`. No assertion test changed. |
| S08 migration patterns | **(c) by rule; instances intact** | `sendStatements_single_observations` (+`samePermits`), `translatesAt_of_outputs` (+`permits`), `Output.Equivalent` no longer reflexive at `.permitted` (`equivalent_equivalence` deleted, `of_eq` + premise). MigrationFrameBoundaries `constant_branch` is generalized only. |
| S09 effect rules & automation | **(c)** | `mem_selectedValues` (+`notPermitted`), `sendReached_single` (+`listed`), `AddCustomerSite.selectListed` adds a premise to the `addCustomer_*` claims, `check_send_single_of_step` gets a premise, and `repeat_customers` under `sql_auto` now needs a hint. Gains: `sql_listed`, `sql_run` permitted rules. |
| S10 query laws | **(c) by rule; instances intact** | `DerivedColumnMigration.translatesAt_of_outputs` gains the equal-predicates premise. The two proofs in `DerivedColumnQueries.lean` apply `runScriptPermits_iff_of_output_eq` for it, and the lemmas `Site.LookupMove.listed` and `Site.ReadPreserved.listed`, added to `DerivedColumnReads.lean`, give its premises. NOT IN / NOT EXISTS laws: no statement change found. |

Matches the prediction of ADR 0035 D13 (M07, M08, M10, S03, S04, S06 to S10 score zero; S05
unknown). For M08, the loss measured in slice 2 is the record test for readers that observe the order
of the kept records. D13 expects more M08 losses (issue 494,
derived sources) in slice 3; those are not measured here.

The table has the 11 groups for which D13 predicts a score of zero or the status unknown under
rule (p2). The table of D13 has one more row, S02, for which it reports no loss. For the other 19
groups (S01, S02, S11 to S17, M01 to M06, M09, M11 to M13), the comparison of section 1 found no
changed claim in their evidence. No separate audit of each of these groups was made, so the
milestone record gives them the status unknown, with no point, until they are checked.

## 3. Other observations

- **Deleted with no full replacement:** `sumCents_claims` (its `Holds ↔` and `Fails ↔` iffs; only
  `always → Fails` remains); the `Fails sumCents cancelLedger` example (now unmodeled); the `¬
  Fails` / `¬ Empty` parts of the small and empty ledger examples; `Output.equivalent_equivalence`
  (no reflexivity at `.permitted`, by design).
- `balance_of_bounds` gives up `Holds` entirely. The new conclusion says only "does not fail and
  does not stop".
- For a subquery, `Query.subqueryRun_clean` and `Query.subqueryRun_of_faultless` require
  certainty of the projected rows. The first-row and derived-source flags also test the
  records when the limit is nonzero or absent. The first-column flag needs only window
  certainty when the query has no limit and its offset is zero.
- `Resolved.Query.described` moved from QueryOutputFacts.lean to QueryReadiness.lean with a new
  definition (`readyWith`). The name is kept, the meaning changed.
- Decision instances `Sql.decidableCheck`, `OutputChoice.decidableChecked`,
  `Sql.decidableExecutionSucceeds`, `Sql.decidableSucceedsFrom` and `Domain.decidable` became
  `noncomputable` and classical at `.permitted`.
- Removed tests: none. The python cases `test_group_cases`, `test_count_cases`, `test_sum_cases`
  and `test_extremum_and_null_cases` moved from `tests/surface_select_rules_test.py` to the new
  `tests/surface_select_aggregate_test.py` (in `nix_suites.json`).
  `conformance_grouping_corpus_writers_test.py` only adds the v59 writer.
- `sorry` / `axiom` / `native_decide` in added Lean lines: none. The only hits are docs/tests
  prose. One code change is `closesChecked` (B/Queries/Automation/SqlSelectSteps.lean), which now
  refuses a proof with `hasSyntheticSorry`, a safety improvement. `Classical.propDecidable` /
  `Classical.byContradiction` are used in PermittedDecision.lean, S6Wp.lean, RunningSumExit.lean
  and SumOrderValues.lean. These are standard axioms.
- Intra-slice churn (not pre-existing, so not in the table): `Sql.check_query_permitted`,
  `Value.sumWeight_inRange` and `sumOrderTest_eq_none` were added and removed or renamed within
  slice 2.
- The A07, A09 and A10 acceptance rows now describe the claims in the aggregate fixtures.

## 4. D9 amendment check on 2026-12-02

S05: The successful-result screen again refutes `asciiClaim` on the ASCII NOCASE witness.
The nonempty sample refutes `Empty`. A sample that satisfies the property leaves the
screen undecided. A run stores its statement predicate. At a permitted output, the sample
and each result admitted by the predicate must satisfy the result claim. A list is readable
when the sample or an admitted result arranges it. At a model step,
`runScriptPermits_of_output` proves that the predicate admits the sample.

| Claim | Outcome after amendment |
| --- | --- |
| `Run.returnsResult_query_iff`, `check_query_returnsResult_iff`, `bridge_instance` | Restored. Each applies to a single SELECT without a premise that the output lists the results. The bridge checks the row list in sample order for each ranked result. |
| `balance_of_bounds` | Restored. Each permitted result of the ungrouped SUM has one row. Lean checked the conclusion `Holds (balance a) db` with the ledger, column and bounds premises. |
| `addCustomer_*` | Restored in a weaker form. The site no longer requires `selectListed`. Its insertion premise must cover every permitted customer selection. The claim over every database and its site instance compile. |
| `holdsSince` and the context row assertions | Restored for row presence over the meaning. The two-state assertions read the statement meaning at the start and the reached database. The law comparing two contexts needs agreement of their meanings at a permitted output. |
| `Output.equivalent_equivalence`, `Output.Equivalent.of_eq` | Restored for a fixed statement meaning. Each output is equivalent to itself. For two distinct meanings, equality of raw outputs alone is insufficient. |
| `sumCents_results`, `sumCents_claims`, `sumCents_overflow`, cancellation example | Still lost in their original generality. Row presence does not determine the numeric value or whether every summation order overflows. |
| Stable representative row claims and `mem_selectedValues` for all outputs | Still lost in their original generality. Different legal orders can select different rows. A sample need not list every permitted result. |
| `Holds.iff_query`, `Empty.iff_query` and laws reading a finite list of selected values | Still require a listing. Their conclusions read the finite evaluator, which can omit permitted results. |
| `Output.Shows`, `Sql.check_query_meaning`, and the issue 499 tactic | Retained. A trace post can inspect the selected output. The tactic introduces the result, arrangement and chosen output with their proofs. The row-only bridge now suffices for its former one-way corollary. |

For the DISTINCT spelling examples, Lean checks the bag on the listed database and the success
of both permitted runs. A stable spelling would depend on the input order.

### Aggregate claims restored before slice 3

Issue 524 restores the following statements over the ranked meaning.

- `customer_counts` and `large_counts` prove `returnsLists (KeyCounts …)`. A key can have
  either spelling from a group under NOCASE.
- All three `repeat_customers` theorems prove `returnsLists (KeptCounts …)`. The procedure
  and automatic proofs use only the catalog fact. `null_having_contrast` returns the empty
  ranked result in every environment.
- `min_amount`, `grouped_empty`, `empty_aggregates` and `null_customers` prove their
  properties for every list of every result.
- On the mixed orders, every list respects the permitted customer spellings, group counts,
  and HAVING choices. The deciding-row witness still admits a customer from another row
  of the same minimum group. GROUP_CONCAT uses a permutation of the input rows.
- With integer or NULL inputs and no overflow in any order, `integer_cents` returns the exact
  ranked singleton. With no overflow, `sumCents_holds` proves `Holds ∧ ¬ Fails ∧ ¬ Empty`.
  The two-row ledger returns 30 and does not fail. The empty ledger returns one NULL row
  and does not satisfy `Empty`.

### Compiled decision audit

Compiled code can test a query result claim with `Run.testResult`, `Holds.test` or `Empty.test`.
The outcome is definite on listed outputs. A permitted sample that fails the property refutes
the claim. A passing sample leaves it undecided. The kernel decision instance still uses
classical decision at `Output.permitted`. The filtered duplicate-key report computes its six
answers with one loop over the compiled result test for comparison with native SQLite.

For program claims, `Check.SufficientTest.check` replaces the compiled check recorded
in section 1. It tests each visited branch once and refutes the claim when a branch fails.
