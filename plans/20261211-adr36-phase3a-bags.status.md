# Status: ADR 0036 Phase 3a PR #1 — `Bags` Relocation, Closure Split, and `module` Conversion

Date: 2026-12-11.
State: DONE.
Task file: [20261211-adr36-phase3a-bags.task.md](20261211-adr36-phase3a-bags.task.md).
Governing ADR: [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md) (D2, D3.3, D4, D5, D6.2, Phase 3a PR #1).
Base branch: `adr-0036-prune-unreached-laws` (`90041f96`, PR #553, stacked on PR #552 `e7014711` / PR #551 `d25e8064` / PR #540 `15600bb4`).
Starting Nix `declarationFingerprints` digest (`90041f96`): `0de7c4525252365bca22cc87a8d39f2675cc0888d7ad970a800f48647015a861` (`14,747` declarations).

## Relevant files

- Target concept: `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags.lean`, `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/**/*.lean`
- Importers: `packages/belay-sqlite-model/Belay/Sqlite/Model/**/*.lean`, `packages/verifier-conformance/VerifierConformance/Tooling/Conformance/PossibleOutputs.lean`, `tests/model/Bags/BagExamples.lean`, `tests/model/Queries/Steps/OrderStepExamples.lean`
- Manifests & checks: `packages/belay-sqlite-model/lakefile.toml`, `tests/test_model_examples.py`, `plans/adr36-phase3a-bags-preservation.json`

## Progress log

- 2026-12-11: Created Phase 3a PR #1 (`Bags`) task and status files stacked on `adr-0036-prune-unreached-laws` (`90041f96`) (`3f50ebe6`); resolved all 4 Claude Code review `should` findings (`20261211T122717Z-3f50ebe6`: aligned `ND.ext`/`ND.instLawfulMonad` target to `Bags/BagLaws.lean` per ADR 0036 D4.2, removed `nix develop` wording, added `just test-nix` and `just test-scheduled-checks`, and pinned D4.2 reachability check to cached Nix `theoremDependencies`).
- 2026-12-11: Completed `Bags` split, `Bags.Exec` facade, `module` + hidden-body conversion, and full Nix verification (`ed3decf2`). Resolved all 4 Claude Code review `should` findings (`20261211T163336Z-ed3decf2`, `must=0, should=4`): added `/-! ... -/` module docstrings to all 24 newly added `Bags` modules, updated `Ranked.Equations.windowLists_cons`'s Verso docstring with case-by-case plain-words restatement and proof sketch, updated status state, and re-verified Nix `publicDocumentation` and `declarationPreservation` (`/nix/store/gr17rwwp97b025a5fvax2d60p0llm111-belay-declaration-preservation`).

## Working-copy changes

The executable facade imports the append operations and their two permutation laws from `Bags.Append`. The two laws justify the quotient lift in `Bag.flatMap`. The public facade exports the standalone laws, including `ND.ext` and the lawful-monad instance in `BagLaws`.

`Ranked.windowLists` has a hidden body. The public equations cover the empty list and the first group. An `export` gives callers the name `Ranked.windowLists_cons` for `Ranked.Equations.windowLists_cons`. The existing private lemma with the same short name keeps its original type and visibility.

### Body exposure

| Declaration | Reason |
| --- | --- |
| `ND` | Applications of the result predicate reduce to propositions. |
| `Bag` | Quotient operations in definitions and signatures require the list-permutation quotient. |
| `Bag.ofList` | Kernel decisions on concrete bags reduce the constructor to a quotient representative. |
| `Bag.Sub` | Its witnesses give the remaining bag and the append equality. |
| `Bag.IsPick` | Proofs construct and project its pairwise, membership, and coverage conditions. |
| `Ranked.GroupCanonical` | Proofs split its singleton and distinct-row cases. |
| `ND.Certain` | Proofs construct and extract the witness of a unique result. |
| `Equivalent` | Clients use the defining equality of observations as a proposition. |

### File inventory

Each row lists the files in one directory.

| Directory | Change | Files |
| --- | --- | --- |
| `packages/belay-sqlite-model` | modified | `lakefile.toml` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model` | modified | `Bags.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags` | added | `Append.lean`, `ArrangeGroupsLaws.lean`, `ArrangeLaws.lean`, `BagLaws.lean`, `CanonicalGroupLaws.lean`, `ChoiceLaws.lean`, `DistinctLaws.lean`, `DistinctPicksLaws.lean`, `DistinctResultsLaws.lean`, `EquivalenceLaws.lean`, `Exec.lean`, `FilterMapLaws.lean`, `NDOrderLaws.lean`, `RankLaws.lean`, `RankListsLaws.lean`, `RankedLaws.lean`, `SampleLaws.lean`, `SliceLaws.lean`, `SqliteWindowLaws.lean`, `SubBagsLaws.lean`, `TieGroupsLaws.lean`, `TraverseLaws.lean`, `WindowLaws.lean`, `WindowListsLaws.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags` | modified | `Algebra.lean`, `Arrange.lean`, `ArrangeGroups.lean`, `Bag.lean`, `Canonical.lean`, `CanonicalLaws.lean`, `CanonicalUnique.lean`, `Choice.lean`, `ChoiceSamples.lean`, `Distinct.lean`, `DistinctPicks.lean`, `DistinctResults.lean`, `Equivalence.lean`, `FilterMap.lean`, `ForallArrange.lean`, `GroupBy.lean`, `GroupByLaws.lean`, `ND.lean`, `NDOrder.lean`, `Permits.lean`, `Rank.lean`, `RankLists.lean`, `Ranked.lean`, `RankedSample.lean`, `Sample.lean`, `Slice.lean`, `SqliteWindow.lean`, `SubBags.lean`, `TieGroups.lean`, `TieGroupsApart.lean`, `Traverse.lean`, `Window.lean`, `WindowLists.lean`, `WindowMap.lean`, `WindowResults.lean`, `WindowResultsLaws.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Certificates` | modified | `Certainty.lean`, `FinderProposals.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Programs/Claims` | modified | `OutputPermits.lean`, `OutputPermitsLaws.lean`, `QueryOutputs.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Evaluation` | modified | `BlockCertificate.lean`, `BlockCertificateLaws.lean`, `NestedCheck.lean`, `NestedCompound.lean`, `PossibleResults.lean`, `PossibleResultsLaws.lean`, `QueryEval.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Steps` | modified | `BlockCertificateLaws.lean`, `BlockListing.lean`, `BlockRelation.lean`, `CompoundRelation.lean`, `DerivedSourceLaws.lean`, `ExpressionTableValidity.lean`, `ExtremumClass.lean`, `GroupInputs.lean`, `JoinBags.lean`, `RankedRun.lean`, `ReaderChoices.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Steps/Finders` | modified | `TieFinder.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Dispatch` | modified | `ExpressionBodyListings.lean` |
| `packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution` | modified | `Output.lean`, `RowOrder.lean` |
| `packages/verifier-conformance/VerifierConformance/Tooling/Conformance` | modified | `PossibleOutputs.lean` |
| `plans` | added | `adr36-phase3a-bags-preservation.json` |
| `plans` | modified | `20261211-adr36-phase3a-bags.status.md` |
| `tests` | modified | `test_model_examples.py` |
| `tests/model/Bags` | modified | `BagExamples.lean` |
| `tests/model/Queries/Steps` | modified | `OrderStepExamples.lean` |

## Nix verification

- `publicDocumentation` produced `/nix/store/bdasryc7ba29fcd7wqqhc8x71r80sv4q-belay-public-documentation-1`. The inventory reports `complete = true`. All 7,261 authored declarations have checked documentation. The counts for ordinary, missing, and unclassified documentation are zero. The inventory excludes 27,939 declarations.
- `declarationPreservation` passed and produced `/nix/store/k96q0rdg2m2knaddjh0b0fqim2bnh6hk-belay-declaration-preservation`. Removing the two new public equations reproduces the parent digest for `90041f96`.
- `declarationFingerprints` produced `/nix/store/vglx812v0mplfj10xhcm1n7zw3192vh7-belay-declaration-fingerprints` with 14,749 rows. The raw `digest.sha256` for Phase 3a PR #2 is `78de75977023702ca501903393b803c03c4da025a8c8cb2174024af654d936bc`.
- `theoremDependencies` produced `/nix/store/j5l16x174p6mi46gfsdzibsjy8qgx97z-belay-theorem-dependencies`. The pinned compiler headers give 29 Bags modules, including `Exec`, and zero law modules. Starting from 65 source definitions and Type-valued instances, the compiled type and body edges reach all 31 source-written theorems (29 public and 2 private). All 9 instances are Type-valued.
- `modelExamplesPackage` produced `/nix/store/5vpk0pldb5j9d0vnr54271fsl8ff720n-belay-model-examples-0.1.0`.
- `verifierConformance` produced `/nix/store/xvhsraakgyb66q1zdjxi05kwzxv34gb3-belay-conformance-package-0.1.0`.
- `surfacePackage` produced `/nix/store/2mglaj7gjqsbza6xf1swhnsya3cdcwwa-belay-0.1.0`.
- The locked verdict produced `/nix/store/21g14zkxlamphrhdyni9fbdd7j52rigx-belay-verdict`. It reports 0 `DISAGREE` across 62 corpora.
- `just test-full` passed: 603 source checks, `publicDocumentation` (`7,261/7,261` checked, `complete = true`), and all 26 Nix `testReports` suites (`/nix/store/cmpsc0mm2afs5vdd2mmk1n1bldkaa0c7-belay-test-reports`).
- `just test-nix` passed: 102 passed, 1 skipped (`dev_loop_test.py`).
- `just test-scheduled-checks` passed: 56 passed (`/nix/store/28lzmnw7hk6yfc6x39r9cyz2hdknfwb1-belay-scheduled-check-reports`).
