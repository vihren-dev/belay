# Status: ADR 0036 Phase 3a PR #2 — `Certificates + Values` Relocation, Closure Split, and `module` Conversion

Date: 2026-12-11.
State: DONE.
Task file: [20261211-adr36-phase3a-certificates-values.task.md](20261211-adr36-phase3a-certificates-values.task.md).
Governing ADR: [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md) (D2, D3.3, D4, D5, D6.1, D6.2, Phase 3a PR #2).
Base branch: `adr-0036-phase3a-bags` (`0856ef30`, PR #554, stacked on PR #553 `90041f96`).
Original exporter (superseded by decision 16). Starting Nix `declarationFingerprints` digest (`0856ef30`): `78de75977023702ca501903393b803c03c4da025a8c8cb2174024af654d936bc` (`14,749` declarations).

## Relevant files

- Target concepts: `packages/belay-sqlite-model/Belay/Sqlite/Model/Certificates.lean`, `Certificates/**/*.lean`, `Values.lean`, `Values/**/*.lean`, `Shared/Values/**/*.lean`, `Frontend/Grammar/Operators.lean`, `Shared/Execution/{Comparison,Counters,RowOrder}.lean`, `Shared/Resolved/{ClockText,DateFunction,JsonFunction,Operators,Profile,ReservedNames,ScalarFunction}.lean`
- Downstream & anchors: `packages/belay-sqlite-model/lakefile.toml`, `packages/belay-sqlite-text/Belay/Sqlite/Frontend/Grammar/CompoundSelect.lean`, `packages/belay/Belay/Sqlite/Frontend/Grammar/SqlNameCorrections.lean`, `conformance/{resolve,query,row_write}_mutants.py`, `conformance/coverage_catalog.py`, `tests/test_model_examples.py`, `tests/concept_dag_ratchet.json`, `plans/adr36-phase3a-certificates-values-preservation.json`

## Progress log

- 2026-12-11: Created Phase 3a PR #2 (`Certificates + Values`) task and status files stacked on `adr-0036-phase3a-bags` (`0856ef30`, PR #554) (`11fb4035`); resolved the single Claude Code review `should` finding (`20261211T180527Z-11fb4035`: corrected `Values/Json/Resolution.lean` Codec reason to `Lean.ToExpr` for `Resolved.JsonFunction`).


- 2026-12-17. Applied owner decision 16. The original exporter reproduced the
  Bags parent digest above. With the revised exporter at f3536ddc the unchanged
  parent model and the relocation have 14,749 identical rows and digest
  `05feb829e0e623eba0b4a8d8493952aa3203d527c9930a186fac249c306116a0`.
  Nix preservation passed with empty exception lists at
  `/nix/store/7af227ais1z143q41mqkmh7vrh7sbapn-belay-declaration-preservation`.
  Use this digest for PR #3 if the inventory stays unchanged.

## Changes

The certainty decision module contains three Boolean functions. The five proofs use these functions in `CertaintyLaws`. The classifier imports the certainty decisions. Its closure excludes `Search` and `FinderProposals`, so their proofs stay with their definitions.

`Values.Exec` exports the executable modules. The public `Values` facade also exports the counter, identifier, row order, JSON group and storage laws. The row comparator proofs and comparison instances used to construct the total row order stay with the order. The public equality characterization uses the same lawful comparison in `RowOrderLaws`.

The move separates two dependencies on higher strata. `queryNumeric` returns the resolution type `ValueIssue`. It now lives in `Shared/Resolved/QueryNumeric.lean`. The syntax recognizer `integerLiteral` takes a `Syntax.Expr`. It now lives in `Shared/Syntax/IntegerLiteral.lean`. `NumericValue.integer?` stays in `Values/Scalar/QueryTerms.lean`. The JSON dispatcher example runs in `tests/model/Values/Json/FunctionExamples.lean`.

### Body exposure

The converted modules add zero `@[expose]` annotations. The executable row order needs the private implementation of the value comparator for its ordering proofs. The storage modules use private imports of the definitions evaluated by their checked numeric examples. The law modules use private imports to unfold the operations in proofs.

### File inventory

The paths below are relative to the repository root.

| Directory | Change | Files |
| --- | --- | --- |
| `conformance` | modified | `coverage_catalog.py`, `mutation_check.py`, `query_mutants.py`, `resolve_mutants.py`, `row_write_mutants.py` |
| `docs/records` | modified | `select-automation-source-map.md` |
| `packages/belay-sqlite-model` | modified | `lakefile.toml` |
| `packages/belay-sqlite-model/Belay/Sqlite` | modified | `Model.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model` | added | `Values.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model` | modified | `Certificates.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Certificates` | added | `CertaintyLaws.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Certificates` | modified | `Certainty.lean`, `FinderProposals.lean`, `Search.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Frontend/Codecs` | modified | `Codec.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Frontend/Grammar` | removed | `Operators.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Programs/Scripts` | modified | `CreateTableRule.lean`, `ExecutionCounters.lean`, `ReadOnlyFrame.lean`, `SqlCounted.lean`, `StatementCountersLaws.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Programs/StatementRunLaws` | modified | `SelectCalmRule.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Evaluation` | modified | `Arithmetic.lean`, `Calls.lean`, `ClockReads.lean`, `Comparison.lean`, `ExprEval.lean`, `ExprFault.lean`, `Functions.lean`, `InValueEqualsLaws.lean`, `PlainInsertRows.lean`, `PossibleResults.lean`, `QueryEval.lean`, `QueryFunctions.lean`, `QueryWindow.lean`, `Scalar.lean`, `Summation.lean`, `UniqueLookupCells.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Preparation` | modified | `Definitions.lean`, `MergedNames.lean`, `Messages.lean`, `Values.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Select` | modified | `ClockText.lean`, `Defaults.lean`, `DuplicateKeyGroupTerm.lean`, `ExprResolutionLaws.lean`, `FunctionCatalog.lean`, `OperandArms.lean`, `OperandTraced.lean`, `QueryTerms.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Steps` | modified | `AggregateChoiceLaws.lean`, `BlockCertainty.lean`, `BlockListing.lean`, `BlockListingDistinct.lean`, `CompoundListing.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Columns` | modified | `Database.lean`, `Defaults.lean`, `ModelProjectionLaws.lean`, `ReadDefaultLaws.lean`, `ReadDefaults.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Ddl` | modified | `StatisticsTables.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/ForeignKeys` | modified | `ForeignKeyLookupAppend.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Rows` | modified | `AdmittedAddColumnLaws.lean`, `LiteralData.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Writes` | modified | `AdmittedCellLaws.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared` | modified | `README.md` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Catalog` | modified | `CatalogObjects.lean`, `ColumnDefault.lean`, `Database.lean`, `StrictTypes.lean`, `TypeAffinity.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution` | modified | `Output.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution` | removed | `Comparison.lean`, `Counters.lean`, `RowOrder.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Resolved` | added | `QueryNumeric.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Resolved` | modified | `CommonTableErrors.lean`, `PragmaSource.lean`, `PrepareErrors.lean`, `ResolvedExprForm.lean`, `Values.lean`, `ViewErrors.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Resolved` | removed | `ClockText.lean`, `DateFunction.lean`, `JsonFunction.lean`, `Operators.lean`, `Profile.lean`, `ReservedNames.lean`, `ScalarFunction.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Syntax` | added | `IntegerLiteral.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Syntax` | modified | `SyntaxExpr.lean`, `SyntaxPragma.lean`, `SyntaxTokens.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Values` | removed | `Arithmetic.lean`, `ByteText.lean`, `Declarations.lean`, `Identifier.lean`, `NumberConvert.lean`, `README.md`, `StoreValue.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Values` | added | `Exec.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Values` | modified | `README.md` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Values/Core` | added | `Arithmetic.lean`, `ByteText.lean`, `ClockText.lean`, `Comparison.lean`, `Counters.lean`, `CountersLaws.lean`, `DateFunction.lean`, `Declarations.lean`, `GrammarOperators.lean`, `Identifier.lean`, `IdentifierLaws.lean`, `JsonFunction.lean`, `NumberConvert.lean`, `Profile.lean`, `README.md`, `ReservedNames.lean`, `ResolvedOperators.lean`, `RowOrder.lean`, `RowOrderLaws.lean`, `ScalarFunction.lean`, `StoreValue.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Values/DateTime` | modified | `ClockReads.lean`, `ClockText.lean`, `DateTime.lean`, `Functions.lean`, `LocalTime.lean`, `Modifier.lean`, `ModifierArithmetic.lean`, `NumericModifier.lean`, `Parse.lean`, `Strftime.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Values/Json` | added | `GroupLaws.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Values/Json` | modified | `Build.lean`, `Bytes.lean`, `Calls.lean`, `Each.lean`, `Edit.lean`, `Extract.lean`, `Functions.lean`, `Group.lean`, `JsonApply.lean`, `JsonFunction.lean`, `Jsonb.lean`, `JsonbOffset.lean`, `JsonbOutput.lean`, `JsonbValid.lean`, `Node.lean`, `PatchPretty.lean`, `Path.lean`, `Read.lean`, `ReadScalar.lean`, `Render.lean`, `Resolution.lean`, `SqlValue.lean`, `Unescape.lean`, `Valid.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Values/Scalar` | modified | `Arithmetic.lean`, `ByteText.lean`, `Codes.lean`, `Failure.lean`, `InValueEqualsLaws.lean`, `LiteralData.lean`, `NumberConvert.lean`, `NumberText.lean`, `Numeric.lean`, `Pattern.lean`, `PrintfNumbers.lean`, `PrintfText.lean`, `QueryTerms.lean`, `Quote.lean`, `ReadDefaults.lean`, `RealText.lean`, `Scalar.lean`, `StoreValue.lean`, `StoreValueLaws.lean`, `Text.lean`, `Utf8.lean`, `Values.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Values/Scalar/Date` | modified | `Printf.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Values/Scalar/Functions` | modified | `Printf.lean` |
| `packages/belay-sqlite-text/Belay/Sqlite/Frontend/Grammar` | modified | `CompoundSelect.lean` |
| `packages/belay/Belay/Sqlite/Frontend/Grammar` | modified | `SqlNameCorrections.lean` |
| `packages/belay/Belay/Sqlite/Queries/Evaluation` | modified | `Values.lean` |
| `plans` | added | `adr36-phase3a-certificates-values-preservation.json` |
| `plans` | modified | `20261211-adr36-phase3a-certificates-values.status.md` |
| `tests` | modified | `concept_dag_ratchet.json`, `test_model_examples.py` |
| `tests/model/Queries/Fixtures` | modified | `Examples.lean` |
| `tests/model/Queries/Preparation` | modified | `IdentifierExamples.lean` |
| `tests/model/Schema/Ddl` | modified | `IdentifierExamples.lean` |
| `tests/model/Shared/Execution` | modified | `RowOrderExamples.lean` |
| `tests/model/Values/DateTime` | modified | `Examples.lean` |
| `tests/model/Values/Json` | modified | `BuildExamples.lean`, `EachExamples.lean`, `ExampleSupport.lean`, `FunctionExamples.lean`, `JsonbExamples.lean` |
| `tests/model/Values/Scalar` | modified | `ByteTextExamples.lean`, `ClockTextExamples.lean`, `Examples.lean`, `KeyExamples.lean`, `NumberExamples.lean`, `PrintfExamples.lean`, `StoreValueExamples.lean` |

## Verification

The source and structural pytest run passed 87 cases across the model package, model examples, directory graph, mutant guards and finder import suites. The checked example policy accepts the JSON codec module and rejects leaves of both converted concepts. The scc 3.7.0 scan covered 2,343 Lean files. The largest had 186 code lines.

Lake shake checked both concept facades and the finder module. Finder proposals retain the two Bags imports used in checked documentation references. Removing them makes the Verso references fail to elaborate.

### Original preservation failure before decision 16

The parent fingerprint exporter hashes the names of universe parameters. Lean includes the defining module path in the fresh universe parameter of each generated enumeration elimination rule. For example, the generated parameter of `Affinity.noConfusionType` contains `Shared.Values.Declarations` in the parent and `Values.Core.Declarations` after the move. Both rules apply `noConfusionTypeEnum` to `Affinity.ctorIdx` with that parameter.

Lean also embeds the source module in the generated implementation names of `bytes!` and `name!`. The parser names and the two macro computations remain identical. The manifest retains the raw parent digest and empty exception lists.

The Nix `declarationPreservation` build failed with exit code 1. Its derivation is `/nix/store/66xwr765r6cks8725qy1wxriwc1ghw7h-belay-declaration-preservation.drv`. The original relocated `declarationFingerprints` output is `/nix/store/9ws8i6j28vjwfdymi8k1w6dmb9dpjim9-belay-declaration-fingerprints`. Its 14,749 rows have raw digest `9a615d446d08f45c1fbf32f729b1078916759af869a351bb067faa307f6408fc`. Decision 16 supersedes this digest.

The diff against `/nix/store/29i3qqd93r6ivzj518y7drcbafkxg25d-belay-declaration-fingerprints` reports two generated macro handlers removed under their old names and added under their new names. Twenty generated rules change their type and body hashes. Each affected type contributes its `noConfusion` and `noConfusionType` rules. The types are `Affinity`, `ArithmeticOperator`, `Collation`, `Comparison`, `CompoundOperator`, `CounterKind`, `Resolved.DateFunction`, `Resolved.JsonFunction`, `Resolved.TrimSide` and `TimeKeyword`. All other rows match, including the example declarations.

### Nix verification outputs

| Check | Result | Output |
| --- | --- | --- |
| `publicDocumentation` | Complete. All 7,261 authored declarations have checked docs. Ordinary, missing and unclassified counts are zero. | `/nix/store/jm1i7gzrkrrric2gwslxisk4i4xm5wmw-belay-public-documentation-1` |
| `modelExamplesPackage` | Passed. | `/nix/store/1r7x89qwfxqzh46sbvpgczs15y1iav4a-belay-model-examples-0.1.0` |
| `verifierConformance` | Passed. | `/nix/store/dpbn5gjdwc4jr93h6ihlpv7pykq5pkai-belay-conformance-package-0.1.0` |
| `textPackage` | Passed. | `/nix/store/q44dfkgf4wxchrpsdbsrln975ll4yjff-belay-sqlite-text-0.1.0` |
| `surfacePackage` | Passed. | `/nix/store/7xdbi9mdjh8v5c8593c9zzi5jd5hvrlz-belay-0.1.0` |
| `testReports` | All 26 suites passed. The source run of `just test-full` also passed 603 cases and 55 subtests. | `/nix/store/rp2p8g6jxy918qwla4mqm4z1n274c2vn-belay-test-reports` |
| `scheduledCheckReports` | All 56 corpus-writer tests passed. | `/nix/store/qvlq15f39g9ykkr46f6amdk5zxzvf0b5-belay-scheduled-check-reports` |
| `verdict` | Zero disagreements across 62 corpora. | `/nix/store/dg2hsgj0fmzj3vpmy5x6s6hfqdrzd8vp-belay-verdict` |
| `theoremDependencies` | Both executable closures satisfy D4.2. | `/nix/store/vagdrwsrsnh8a57iplrg4fy4vryqnmpn-belay-theorem-dependencies` |

The D4.2 audit took import headers from the pinned compiler with `lean --deps-json`. It matched source declarations against the selection ranges and private user names in the Nix graph. It followed compiled type and body edges from the source definitions and Type-valued instances in each closure.

| Executable root | Model modules | Law modules | Roots | Reached / required theorems and Prop instances |
| --- | ---: | ---: | ---: | ---: |
| `Certificates.Certainty` | 1 | 0 | 3 | 0 / 0 |
| `Values.Exec` | 75 | 0 | 530 | 16 / 16 |

The Values closure contains 13 source theorem declarations and three Prop-valued instances. Five of these 16 declarations are private. Six Type-valued instances contribute executable roots.

The host Nix suite passed all 103 selected tests. The first full run found that the mutant generator copied the module header of `Values.Scalar.LiteralData` into the middle of its generated program. The generator now copies the public section of that module. The targeted error-seeking generation test passed with the correction. A concurrent run exceeded the existing 120-second limit for the generated program. The same Nix model suite then passed all 90 tests in isolation, and the final full run passed.

The selected identifier and row-write mutant measurements passed. The two comparison mutants, `integer_as_double` and `text_without_case`, failed while compiling the lawful equality proof for the total row order. Both failures also occur on the parent. The parent classifier imports `Shared.Execution.RowOrder` through `Shared.Execution.Output`. Compiling the two original edits separately against the parent's Nix model reproduced each error in `Shared/Execution/RowOrder.lean` at line 63. The original edits could not produce runtime verdicts on either revision. The revised tests below target the SQL keys.

## Review of f2898688

- 2026-12-17. Restored the lawful equality assumption in the plain-words docstring of
  window_of_certain, explained why the executable and law modules are separate,
  and updated the execution profile path. Checks include the package builds,
  documentation inventory and declaration preservation.

- 2026-12-17. Corrected the description of the documentation fix after
  review of d78a2402. The Lean formula stayed the same.
- 2026-12-17. The comparison mutants now inject integer rounding and ASCII
  case folding into BINARY SQL comparison keys. This isolates both faults
  from the row-order equality proof. The checks are the existing
  integer_as_double and text_without_case cases in
  tests/conformance_query_mutants_test.py and tests/mutant_guards_test.py.
  The expected verdicts and production code stay the same.

## Reviewed model on 2026-12-17

Claude reviewed 917c1236 without findings. The Nix outputs below supersede
the earlier inventory and documentation outputs after the docstring edits.
The original model at f3536ddc and the reviewed relocation have byte-identical
fingerprints.jsonl files. Use the decision 16 digest for PR 3,
`05feb829e0e623eba0b4a8d8493952aa3203d527c9930a186fac249c306116a0`.

| Check | Nix store output |
| --- | --- |
| Preservation with no exceptions | `/nix/store/26zdrhlznxvcv3hj022mcs00qmaarn99-belay-declaration-preservation` |
| Fingerprints | `/nix/store/x11f671g3q0kxdba8ngi1bjwxv5bnx2s-belay-declaration-fingerprints` |
| Documentation, 7,261 of 7,261 | `/nix/store/b8bccgk7wwdih4fq7d1v6q0s641z6r70-belay-public-documentation-1` |
| Dependencies, 1,666 of 1,666 modules | `/nix/store/ykbh78nyw64djk54rdwbwbwd41y59xkl-belay-theorem-dependencies` |

The import sets match the earlier audit. Following type and body references
in the new graph reproduced the D4.2 table above. The three Certainty roots
need no theorem. The 530 Values roots reach all 13 source theorems and all
three proof instances. Neither set contains a law module.

## Completion on 2026-12-17

The reviewed model passed all 26 Nix suites (1,600 tests, zero skips) in
`/nix/store/02s6b8kgqh7rpsp5060nwdq7rajs8j3c-belay-test-reports`.
An earlier parent run timed out during the package ownership fixture. That
suite passed in isolation and in the reviewed run with three concurrent Nix jobs.
The host Nix suite passed 103 tests. All 56 scheduled checks passed in
`/nix/store/sf24v739z4pf8fss7rgad55nz3sf0mqm-belay-scheduled-check-reports`.
The judge reported 5,824 agreements, 2,102 unsupported cases and zero
disagreements across 62 corpora in
`/nix/store/2xkk0fjxakchmbv4pp6c89yc6jd9pzww-belay-verdict`.
