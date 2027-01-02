# Long-term Lean simplification goal

Date: 2026-10-28. Status: ACTIVE; objective accepted by the owner on this date.
Audience: designers, implementers and reviewers.
Owner request: roughly halve the Lean code while keeping at least 90% of current
functionality. This objective guides ADRs [0025][adr25], [0026][adr26] and later work.

## Objective and constraints

Reduce maintained, first-party Lean code to **at most 45,000 non-comment,
nonblank lines**, while retaining **at least 90% of the fixed capability baseline**
below and every essential capability. Preserve the semantics, mathematical
strength and trust guarantees of retained capabilities. Prefer generalization
and deletion of duplication. Public names and module boundaries may change.

45,000 is the operative threshold; "roughly halve" describes its scale.
The measured baseline is 88,030 lines, replacing the initial estimate of 87K.
ADRs 0025/0026 are the first workstreams, not evidence that they alone reach 45K.
Their current full-preservation requirements remain in force. The 90% floor
does not authorize an implementer to remove features or weaken those contracts.
Each capability loss needs an explicit owner decision and the corresponding
specification amendment before implementation. One set of losses is approved,
and no others.

Approved on 2026-11-30 (ADR 0035, owner decision 13): the capability losses
that ADR 0035 section D13 records for the program rule (p2). The groups M07,
M08, M10, S03, S04 and S06 to S10 are projected to score zero when ADR 0035
as a whole is implemented, and S05 is not yet known. Until then the latest
milestone record applies. The owner decided that the capability score does
not gate ADR 0035. The scoring rule and the thresholds of this document do
not change, so the goal is not met while these losses stand. The milestone
record of each slice of ADR 0035 will record the losses measured by then.

## Fixed source baseline and counting scope

Baseline: `ad5684bb16e346310e17635832699cc7e23254c3`, the reviewed spec branch
on production main `3e2212ed6983`. Counter: **scc 3.7.0**, sum of its `Code` field.
Count tracked, first-party `.lean` files, including imports, proofs, examples,
test fixtures, Lean tooling and Lake files. Count duplicates; use no deduplication,
generated-file detection or large-file exclusion switches.

Exclude dependencies, build outputs and generated case instances. The only
tracked historical exclusions at baseline are `experiments/proof-boundaries`,
`experiments/proof-simplification` and `experiments/surface-s1`: 31 files,
1,835 code lines. These frozen experiments remain replayable. New maintained
code counts wherever it is placed, including under `experiments/`.

| Scope | Files | Code lines |
| --- | ---: | ---: |
| Model | 878 | 56,376 |
| Surface | 245 | 12,817 |
| SQL text package | 33 | 1,899 |
| Conformance package | 17 | 973 |
| Public documentation tools package | 2 | 134 |
| **All packages** | **1,175** | **72,199** |
| Test fixtures | 246 | 15,608 |
| Other Lean tooling and conformance | 2 | 223 |
| **Counted total** | **1,423** | **88,030** |

The baseline was counted in a standalone Nix derivation using the repository's
locked nixpkgs and a frozen copy of the tracked files. Its `counts.json` and
`baseline.json` retain the totals, exact revision and file list:
`/nix/store/kjhi4725xx8lwxhxpjcrx64xf2ncsz7k-lean-simplification-baseline-20261028`.
This is source-size evidence, not proof or conformance acceptance.

To recount the baseline, use a clean checkout of that exact revision and scc
3.7.0. The file list and file contents must come from the same revision:

```bash
mapfile -d '' lean_files < <(jj file list -r @ \
  -T 'path ++ "\0"' 'glob:**/*.lean ~ experiments')
test "${#lean_files[@]}" -eq 1423 || exit 1
timeout 60 scc --no-gitignore --no-ignore --no-scc-ignore \
  --format json "${lean_files[@]}"
```

The blanket `experiments` exclusion in this baseline-only command is valid
only at the recorded revision. At later milestones select all maintained files
and exclude only the frozen historical inputs above; record any scope changes.
Use the same counter and show packages and tests separately.

Embedded Lean in Python templates is outside this standalone-file metric;
generated case instances are not counted repeatedly. Moving maintained logic
into templates, generators, another language, another repository or an excluded
directory earns no reduction credit. Record transferred code separately and
include it in the goal total until equivalent maintenance work is actually
removed. Line packing, removing required documentation or dropping unique test
coverage does not satisfy the objective. The complete implementation, including
new abstractions, instances, tactics and migrated clients, determines the saving.

## Fixed capability baseline

The unit is an existing capability group, not a theorem name, test count or
percentage of all SQLite behavior. There are **30 equally weighted groups**;
success requires **at least 27 retained groups**, including the essential ones.
All scope references here mean their contents at `ad5684bb`, not later edits.

**S01–S17** are the 17 implemented rows, in order, of the baseline
[ADR17 capability inventory][surface]. Each row's entire behavior, contract and
linked acceptance evidence defines one group. S01–S04 (SQL text, databases,
programs and universal claims) and S06 (complete-execution equivalence) are
essential. Names such as `Holds.iff_selectOne_count` identify the old API;
equivalent generic derivations retain the capability without retaining the name.
Explicit deferrals in that inventory are outside the baseline.

**M01–M12** use the baseline [supported subset][subset] and [execution profiles][profiles],
including their existing restrictions and distinctions between syntax, resolution
and execution. M13 uses [ADR22][adr22] and the existing mathematical contracts
identified by ADR25/26's target inventories, not their proposed implementations.

| ID | Complete baseline capability group |
| --- | --- |
| M01 | Catalogs, table shapes, affinities, defaults, constraints, generated columns, STRICT and WITHOUT ROWID. |
| M02 | Supported CREATE/DROP/ALTER operations, renaming, DROP COLUMN and dependent-object handling. |
| M03 | INSERT VALUES/SELECT, UPDATE, DELETE, RETURNING, UPSERT and conflict algorithms. |
| M04 | Foreign-key enforcement, selected mappings, NULL behavior and supported actions. |
| M05 | Supported triggers, recursive triggering, WHEN/RAISE and triggered writes. |
| M06 | Projection, filtering, FROM-less queries, joins and merged names. |
| M07 | Aggregation, grouping, DISTINCT/HAVING, compounds, ordering and LIMIT/OFFSET alternatives. |
| M08 | Expression/correlated subqueries, derived sources, nonrecursive CTEs and views. |
| M09 | Non-JSON value operations/functions, numeric conversions, collations, text and date/time functions. |
| M10 | JSON/JSON5/JSONB, JSON sources/aggregates, subtype and fault behavior. |
| M11 | Parameters, clocks, counters, transactions, snapshots and continuing/stopping execution outcomes. |
| M12 | Supported metadata/check pragmas and connection settings. |
| M13 | Independent validity/FK atoms, conditional preservation and the model proof guarantees targeted by ADR25/26. |

A group receives one point only when its complete baseline capability remains.
A partial loss, narrower supported domain, stronger proof assumption, weaker
conclusion or missing execution quantifier receives zero. Renaming and generic
proof derivation receive full credit when the original claims remain derivable.
Unverified retention is recorded as unknown and earns no point until checked.
Record both a direct loss and any consequential losses in other groups; do not
silently count dependent capabilities as retained. New features do not offset
losses, and splitting or regrouping the baseline cannot improve the score.

Kernel trust, honest supported/unsupported boundaries and SQLite semantics for
retained behavior are mandatory regardless of score. Preserve error and output
observations, all relevant execution branches, transaction snapshots and the
actual premises of retained proofs. Existing native conformance, kernel proofs,
checked documentation and client applications establish retention. Passing tests
alone does not establish unchanged theorem strength or full group retention.

## Milestones and decisions

At substantial milestones, record the revision, package/test/other code totals,
net change including supporting abstractions, retained/unknown/lost group IDs,
essential-capability status, evidence and any owner-approved losses. Keep the
baseline denominator fixed. Counter or scope changes require a comparable
baseline recount, not a fresh budget. Temporary growth within a refactor is
allowed; measure its completed result. Source reduction implies no speedup.

| Milestone | Packages | Tests | Other | Total | Capability status and decisions |
| --- | ---: | ---: | ---: | ---: | --- |
| Baseline `ad5684bb`, 2026-10-28 | 72,199 | 15,608 | 223 | 88,030 | 30/30 by baseline definition; all essential groups present; no approved losses. Nix source count above. |
| ADR25/26 `23a3427b`, 2026-10-28 | 70,876 | 15,919 | 223 | 87,018 | Net -1,012 lines; 30/30 retained. Unknown: none. Lost: none. All essential groups retained; no approved losses. |
| Directories by division and team, on main `d9e10661`, 2026-11-11 | 74,278 | 20,205 | 245 | 94,728 | Net +1,277 lines from main `d9e10661` (72,955 / 20,251 / 245 / 93,451): header lines of 399 new files. The move changes no declaration, so no group changes. A local count; [status](../../plans/20261110-ownership-reorganization.status.md). |
| Exact statement steps, ADR 0033, 2026-11-24 (change `tnpnkkynsupz`) | 77,369 | 20,888 | 572 | 98,829 | Pilot start `b7854558` was 76,941 / 19,992 / 572 / 97,505. The local D11 count gives a net increase of 1,324 lines. All 30 groups retained, including the five essential groups. [Inventory, witnesses and Nix acceptance](../../plans/20261124-step-rule-inventory.status.md). |
| Query results as bags, ADR 0034, 2026-11-29 (change `pmvpzukutqxx`) | 80,154 | 21,298 | 572 | 102,024 | From `main` `73f2ad80` (78,290 / 21,210 / 572 / 100,072), a local count with scc 3.7.0 gives a net increase of 1,952 lines; the owner accepted it on 2026-11-29 (ADR 0034, owner decision 5). All 30 groups retained, including the five essential groups: M07 gains the tie groups in the output, M03 returns its rows as a bag, and claims that a result without ORDER BY is one sorted list are restated on bags, so S04 and S06 count as retained (owner decision 4). [Status](../../plans/20261128-bag-results-integration.status.md). |
| Composed query meaning, ADR 0035 slice 1, 2026-11-30 (change `zqkkwnqr`) | 81,138 | 21,298 | 825 | 103,261 | From the start of the slice, `0422248b` (80,154 / 21,298 / 825 / 102,277), a local count with scc 3.7.0 gives a net increase of 984 lines: the additions to the bag module and the new module `Certificates/`. Other code has 253 lines more than in the row above: the Lean files of `experiments/realizable-results/` (issue 496), added before the slice. The slice changes no claim and no evaluator, so all 30 groups are retained, including the five essential groups; the approved losses of ADR 0035 start in slice 2. [Status](../../plans/20261130-composable-bag-results.status.md). |
| Meaning of one block and `Output.permitted`, ADR 0035 slice 2, 2026-12-02 (change `zqtlrqlulumn`) | 89,784 | 22,408 | 825 | 113,017 | From the end of slice 1 (81,138 / 21,298 / 825 / 103,261), a local count with scc 3.7.0 gives a net increase of 9,756 lines: the steps and the meaning of one block, the certificates and finders, the readiness check, the rule (p2) with `Sql.check_query_meaning`, and their tests. The approved losses of ADR 0035 (owner decision 13) start here. By the scoring rule, M07, M08, M10, S03, S04 and S06 to S10 score zero: general laws get the premise that the output is not `Output.permitted` or that the query is listable, and claims about a query that is not listable are restated over the meaning or weakened. For M08, the measured loss is the stricter premise `Query.distinctRecordsCertain` of its two subquery laws; the losses from derived sources that D13 expects in slice 3 are not measured yet. S05 is unknown: the check screen reports a run with `Output.permitted` as undecided. The other 19 groups, among them the essential groups S01 and S02, are unknown and earn no point until they are checked: the comparison of the statements found no changed claim in them, but no audit of each group was made. The essential groups S03, S04 and S06 are in the approved losses. [Changed claims and evidence for each group](../records/adr-0035-slice-2-changed-claims.md). [Status](../../plans/20261130-composable-bag-results.status.md). |
| End of ADR 0035 slice 2, with the amendment of D9, 2026-12-02 (commit `18c854f5f555`) | 90,334 | 22,420 | 825 | 113,579 | From the row above (89,784 / 22,408 / 825 / 113,017), a local count with scc 3.7.0 gives a net increase of 562 lines: the split of the definitions that the case classification runs from the laws of the steps, the corrections after the external review, the row order with a tie-break for integers, and the amendment of D9 (accepted by the owner on 2026-12-02), in which a claim about a query at `Output.permitted` reads the meaning of the statement. The amendment restores `Holds` in `balance_of_bounds`, the SELECT result bridges without a premise on the catalog, the row-presence assertions of S07 and the equivalence laws of outputs for a fixed meaning. The aggregate claims keep their slice-2 form. One capability is lost, in the essential group S02 (ADR 0035, D13): compiled code cannot decide a claim about a query (`decide (Holds q db)` in a `def`); the kernel decides it on listed outputs, and the one compiled caller, the report of `tests/surface/Queries/Tests/FilteredDuplicateKeyExamples.lean`, now uses checked evidence. By the scoring rule a partial loss gives zero points, so S02 scores zero. This loss is not among the losses approved on 2026-11-30; the owner decision on it is pending. The scores of the other groups in the row above are not measured again. [Changed claims](../records/adr-0035-slice-2-changed-claims.md). [Status](../../plans/20261130-composable-bag-results.status.md). |
| ADR 0035 slice 2 after the external review, 2026-12-04 | 90,227 | 22,510 | 825 | 113,562 | From the row above, a local count with scc 3.7.0 gives a net decrease of 17 lines: packages decrease by 107 and tests increase by 90. One traversal replaces the four files of the compiled program checks. A claim at `Output.permitted` now also requires its property of the sample (second amendment of D9, which awaits the owner's acceptance). Compiled code tests a claim about a query with `Holds.test`, `Empty.test`, `Fails.test` and `Run.testResult`: the outcome is holds, fails or undecided, and it is definite on listed outputs. So the S02 capability of the row above returns in a different form, without a compiled `Decidable` instance; the owner decision on its score is pending. The screen of `#sql_check` reads row assertions in postconditions. `Query.subqueryRun_of_certainRows` gives the subquery run from the row test of DISTINCT. The scores of the other groups are not measured again. [Status](../../plans/20261130-composable-bag-results.status.md). |
| Foundation of ADR 0035 before slice 3, issue 524, 2026-12-04 (commit `e2081b3f012e`) | 88,695 | 21,911 | 825 | 111,431 | From the row above, a local count with scc 3.7.0 gives a net decrease of 2,131 lines: packages decrease by 1,532 and tests by 599. The cumulative decrease from the end of slice 2 (113,579) is 2,148 lines. One relation (`Query.blockMeaning`) and one certificate (`BlockCertificate`) give the meaning of a block; the generic `Step` and `Finder` combinators are deleted, and `Model/Certificates/` with `Model/Queries/Steps/` has 3,654 lines (5,566 before). The verdict check of commit `5bfb16fc3de9` passes with `integrity/judge.lock.json` unchanged: the 59 numbered corpora and `synthetic-workload` give 5,799 predictions that agree. `Output.Permits` admits each arrangement of the sample. Compiled screens read query assertions in the four Hoare forms. The subquery laws of readers of the bag take the row test of DISTINCT again (M08). Aggregate rules for COUNT, MIN, MAX, SUM, grouped counts and HAVING are in `packages/belay`, and the 15 aggregate surface modules state their claims for every ranked result again (M07 and S04 claims that slice 2 weakened). The scores of the groups are not measured again; the owner decision on S02 is pending. [Status](../../plans/20261204-adr35-pre-slice-3.status.md). |
| End of ADR 0035 slice 3, 2026-12-06 (commit `adcf43682e55` with the two fixture lines of commit `d6ae7114`, without the slice 4 commits; a later change of the commit order replaced both commits, and their model changes are now `zostppkxpwoz` and `lwyoxwkymzym`) | 92,227 | 23,003 | 825 | 116,055 | From the row above (88,695 / 21,911 / 825 / 111,431), a local count with scc 3.7.0 gives a net increase of 4,624 lines: packages increase by 3,532 and tests by 1,092. The guess of ADR 0035 D13 for the slice was 250 to 450; by D13 the slice records the count and the work continues. The main costs are the proofs of the demand of a compound over every choice of its operands, the readiness law over every valid certificate, and the end-to-end laws of the dispatcher. Derived sources, CTEs, views and compound terms get one composed meaning with a certificate for each occurrence, and the dispatcher reads one nested answer. Seven records of the frozen corpora became modeled and no modeled prediction changed (verdict at commit `3c4b9655`, which the same change of the commit order replaced: no DISAGREE). Changed claims: the refusal laws read the dispatched answer, and `Resolved.Query.outputOn_clean` gets the premise that dispatch selects the block evaluator. Three refusal fixtures became answers (the A17 derived window, the derived source and the view). Kind (i) of D13: queries over a derived SUM whose result depends on the input order are refused. Kind (ii) of D13: conservative refusals where SQLite reports an error in both orders and the two model certificates end differently (issue 528). Three admission tests keep a statement on the answer of slice 2: a DISTINCT child that can keep one of two rows with different sort values while its parent reads their order (issue 527), a UNION, INTERSECT or EXCEPT whose kept representative is not certain, and an unordered window on a compound with a set operator whose cut can change which visible rows stay. The scores of the groups are not measured again. [Changed claims](../records/adr-0035-slice-3-changed-claims.md). [Status](../../plans/20261130-composable-bag-results.status.md). |
| End of ADR 0035 slice 4 without completeness, 2026-12-07 (commit `af1c9137`, which a later change of the commit order replaced; its model change is now `plzsylskxxuq`) | 94,383 | 23,967 | 572 | 118,922 | From the row above (92,227 / 23,003 / 825 / 116,055), a local count with scc 3.7.0 gives a net increase of 2,867 lines: packages increase by 2,156, tests by 964, and other code decreases by 253 (the Lean files of the realizability experiment are deleted). By D13 the slice records the count and the work continues. The main costs are the meaning of a root with expression readers with its soundness, the total-read test with its law, and the laws of the dispatcher. Expression subqueries get shared reads through the certificate table, and the dispatcher first keeps the answer of the raw run for a root with plain scans and no inherited aggregates, and for an exact result or error whose records and reads are fixed. For the other roots, it gives a permitted sample where the reads are total, the readiness check gives a successful end, the sample run has a ranking and the admission test passes. Six records became modeled: two of corpora 59 and 60, and the four of corpus 61; no modeled prediction of a frozen corpus changed (verdict: no DISAGREE). Corrected exact claims: scalar aggregates that read their input in scan order, for example `SELECT (SELECT group_concat(x) FROM t)`, give a permitted output or no output. Right outputs lost, pending an owner decision: `SELECT (SELECT sum(x) FROM t) LIMIT 0` with a sum that overflows in one input order, and a compound whose skipped term has a subquery with an unbound LIMIT (issue 530). Outputs weaker than necessary: issue 531. Completeness and the exact listing for these roots are not proved. |
| End of ADR 0035 slice 4, with completeness and the bounded listing, 2026-12-07 (change `onvrwmvm`) | 96,547 | 24,203 | 572 | 121,322 | From the row above (94,383 / 23,967 / 572 / 118,922), a local count with scc 3.7.0 gives a net increase of 2,400 lines: packages increase by 2,164 and tests by 236. By D13 the slice records the count and the work continues. The main costs are the proof that one derivation reads finitely many enclosing rows, the realization of each permitted ranking by a certificate table, and the membership law of the lister. `ExpressionRoot.complete` and `ExpressionRoot.check_complete` give the completeness half of Level 1 for each root with a permitted output of the row above. `ExpressionRoot.listings` returns a list of results or declines. It can return a list, within a work budget of 4,096 units, for a root that projects or filters the seed or one unconditional table scan and has one expression subquery of these forms: an independent ungrouped `group_concat` without HAVING on the seed, or a scalar read, or a membership read that depends on the enclosing row, whose body gives a fixed ranking or a listable window that can cut a tie. `ExpressionRoot.mem_listings_iff` proves that a returned list has exactly the permitted results. Where the lister declines, the output of the row above stays. For example, `SELECT (SELECT group_concat(x) FROM t)` on the rows 1 and 2 changes from a permitted sample to one of `1,2` and `2,1`. The verdict check on the tree with the judge commits passes with `integrity/judge.lock.json` unchanged and gives the counts of the row above: 5,822 AGREE, 2,104 MODEL_UNSUPPORTED, no DISAGREE. The equality of each prediction with the row above is not verified by a Nix check. No capability is lost. Outputs that stay a permitted sample or stay unmodeled: issue 531. The amendment of D11, which has the bound of the listing, awaits the owner's acceptance. The scores of the groups are not measured again. [Changed claims](../records/adr-0035-slice-4-changed-claims.md). [Status](../../plans/20261130-composable-bag-results.status.md). |
| ADR 0035 slices 3 and 4 after the external review, 2026-12-07 (the model commits up to change `lulouznq`) | 96,551 | 24,203 | 572 | 121,326 | From the row above (96,547 / 24,203 / 572 / 121,322), a local count with scc 3.7.0 gives a net increase of 4 lines in the packages from the corrections of the external review: the structural refusal rule for order-sensitive reads that the block evaluator answered exactly (issue 494) and the refactor commits after its reviews. Capability: the rule removes wrong exact results and also right exact results; `docs/records/adr-0035-slice-3-changed-claims.md` lists them, and the owner has not decided on these losses. |
| Start of the ADR 0036 stack, 2026-12-09 (`6cc78de7`) | 96,768 | 24,257 | 572 | 121,597 | After changes to finders, readiness and row order, the stack starts 271 lines above the last recorded milestone. |
| ADR 0036 through slice 2, 2026-12-10 (`b500e13c`) | 88,264 | 32,813 | 864 | 121,941 | Up 344 lines including tooling. The example transfer earns no reduction credit. |
| ADR 0036 Stage 2b, 2026-12-10 (`90041f96`) | 86,659 | 32,813 | 864 | 120,336 | Pruning removed 1,605 lines. The assessment below carries forward 20 unknown groups and 10 prior losses through Phase 4. |
| ADR 0036 Phase 3a, 2026-12-18 (`d93adc33`) | 104,290 | 32,767 | 946 | 138,003 | Encapsulation added 17,667 lines before consolidation. |
| ADR 0036 Phase 3b, 2026-12-19 (`0a26bb0b`) | 90,993 | 32,767 | 946 | 124,706 | Model consolidation removed 13,297 lines. |
| ADR 0036 Phase 4, 2026-12-19 (`3291cbce`) | 89,906 | 32,765 | 975 | 123,646 | Surface consolidation removed 1,060 lines. Net growth was **2,049 lines** from the stack base and **2,320 lines** from the last recorded ADR 0035 milestone. |
| Native SQLite import, 2026-12-19 | 90,120 | 32,804 | 678 | 123,602 | Nix scc 3.7.0 against `d9ed9e42` (123,349 lines in the fixed scope) adds 214 package lines and 39 test lines. The optional reader adds file and memory import. No fixed capability was removed or rescored. [Status](../../plans/20261219-native-import.status.md). |
| SQLite automatic keys, 2026-12-19 | 90,871 | 33,016 | 678 | 124,565 | A Nix comparison with scc 3.7.0 against the native reader (123,602 lines) adds 751 package and 212 test lines. Both counts exclude the three frozen experiments listed above. The model gains sequence storage, allocation and replay. Ordinary key allocation retains its original path. No new capability score was assigned. [Status](../../plans/20261219-autoincrement.status.md). |
| ADR 0037 N1–N3, 2026-12-26 (change `nptpuxrr`) | 96,291 | 33,845 | 684 | 130,820 | The fixed scope adds 1,229 package lines and 277 test lines over `645c4d59`. S03, S04, S06, S08, S15 and M11 retain their roles with concrete replies and explicit state. S09 retains the UPDATE check and printed proof at the original budget. No approved losses or changes to the essential groups. [Evidence](../../plans/20261225-adr37.status.md). |

### ADR 0036 through slice 2

The counts use scc 3.7.0 on tracked Lean files in the fixed scope.
The 121,326 lines recorded for ADR 0035 match the audited snapshot
`c26a6d55`. The stack starts later, at `6cc78de7`.

ADR 0036 slice 2 moves 249 files with 8,542 Lean code lines (scc 3.7.0) to
`tests/model/`. Of these, 239 files with 8,376 lines came from
`packages/belay-sqlite-model/` and 10 files with 166 lines came from
`packages/verifier-conformance/`. The transfer leaves the maintained total
across `packages/` and `tests/` unchanged and earns zero line-reduction credit. The new conformance root adds 19 import lines.

### ADR 0036 before Phase 3a, 2026-12-10

The pruning change starts at `b500e13c`. Both counts use scc 3.7.0 on the
tracked Lean files in the fixed scope.

| Scope | Before | After | Code lines removed |
| --- | ---: | ---: | ---: |
| Packages | 88,264 | 86,659 | 1,605 |
| Tests | 32,813 | 32,813 | 0 |
| Packages and tests | 121,077 | 119,472 | 1,605 |
| Other maintained Lean | 864 | 864 | 0 |
| All maintained Lean | 121,941 | 120,336 | 1,605 |

All 1,605 lines count toward the goal. The change removes proofs and their unused module headers and imports. It transfers no code. The [pruning
record](../../plans/20261210-adr36-prune-unreached-laws.status.md) lists the
candidates kept for proof contracts, source references and their dependencies.

The change removes 133 theorems and one predicate. Nix `declarationFingerprints`
contains 14,747 declarations. The raw `digest.sha256` is
`0de7c4525252365bca22cc87a8d39f2675cc0888d7ad970a800f48647015a861`.

The Nix reachability audit counts 3,111 model theorems and 41,628 theorem
code lines. It reaches 1,956 theorems. The remaining 1,155 theorems account
for 14,342 code lines. Of those theorems, the audit finds 401 named only in
tests or documentation. The locked verdict reports 5,824 agreements, 2,102
unsupported predictions and zero disagreements across all 62 corpora.

The assessment carries forward the last recorded group scores. This pruning
identified no additional loss. A complete audit against the fixed baseline
is still needed to award points to the unknown groups.

| Fixed-baseline assessment | Groups |
| --- | --- |
| Retained and verified in full | None |
| Unknown | S01, S02, S05, S11–S17, M01–M06, M09, M11–M13 |
| Lost in the prior ADR 0035 assessment | S03, S04, S06–S10, M07, M08, M10 |

This gives 0 verified points, 20 unknown groups and 10 previously scored
as lost. Essential S01 and S02 remain unknown. Essential S03, S04 and S06
carry their prior losses. The owner decision on S02 and a full reassessment
after the restored claims in S04, S07, M07 and M08 remain open.

### ADR 0036 Phase 3a, 2026-12-18

Phase 3a introduced module boundaries across the model. Separate proof
modules import the definitions whose bodies they need with `import all`.
Other consumers use public equations and laws. The declaration inventory
grew from 14,747 after pruning to 15,236 at the
[Phase 3a Codec tip](../../plans/20261218-adr36-phase3a-codec.status.md),
an increase of 489 declarations. The line totals include the imports
and repeated module context that Phase 3b consolidated.

At Phase 4, 139 of those additions appeared among the 1,279 theorems
in the Nix `unreachedModelLaws` report. Their reported bodies and
statements account for 724 code lines. To reproduce the count, match
the eight Phase 3a manifests' `newlyAdded` names against the report's
`unreached` names at `3291cbce` and sum `codeLines`. The report measures
reachability from fixed roots. A separate usage and capability audit
must precede any deletion.

Packages grew by 17,631 lines and other maintained Lean by 82. Tests
shrank by 46. The net increase was 17,667 lines. Phases 3b and 4 together
removed 14,357 lines, leaving 3,310 more than after Stage 2b. The
capability assessment above carries forward without a new score.

### ADR 0036 Phase 3b, 2026-12-19

The comparison starts at the Phase 3a Codec tip `d93adc33` and ends
with the [Phase 3b Codec change](../../plans/20261218-adr36-phase3b-codec.status.md).
A standalone Nix build used scc 3.7.0 from the repository pin. Both
snapshots use the fixed scope above, including the same three historical
exclusions. The count includes package roots, examples and Lake files.

| Scope | Before | After | Code lines removed |
| --- | ---: | ---: | ---: |
| Packages | 104,290 | 90,993 | 13,297 |
| Tests | 32,767 | 32,767 | 0 |
| Other maintained Lean | 946 | 946 | 0 |
| All maintained Lean | 138,003 | 124,706 | 13,297 |

All 13,297 lines count toward the goal. The reduction comes from shared
module headers, imports, namespace blocks and declaration context. No
code moved outside the count. The model directory went from 1,408 files
to 448. The ADR estimated 250–300 files. The split preserves separate
executable and proof imports and isolates the structural consumer from
compiler attributes.

This reorganization claims no new capability points. The existing
assessment of 20 unknown groups and 10 prior losses carries forward.
The declaration comparisons check preservation across Phase 3b. They
do not reassess the fixed capability baseline.

### ADR 0036 Phase 4, 2026-12-19

A standalone Nix comparison with the pinned scc 3.7.0 measured
[Phase 4](../../plans/20261218-adr36-phase4-surface.status.md)
against Phase 3b Codec using the same fixed scope and exclusions.

| Scope | Before | After | Code lines removed |
| --- | ---: | ---: | ---: |
| Packages | 90,993 | 89,906 | 1,087 |
| Tests | 32,767 | 32,765 | 2 |
| Other maintained Lean | 946 | 975 | −29 |
| All maintained Lean | 124,706 | 123,646 | 1,060 |

The six concepts replace 344 nested surface files with 129. The largest
has 277 code lines. Shared module context and fewer imports save 1,132
lines there and 31 in the SQLite entry point. Listing one module per
line in the Lake file adds 76. Two fixtures each import a consolidated
module once in place of its two predecessors. The extended declaration
exporter adds 29 lines. The net saving is 1,060 lines. The capability assessment carries forward 20 unknown
groups and 10 prior losses, with no new points claimed.

### ADR 0036 compiler substitutions, 2026-12-23

A standalone Nix comparison used scc 3.7.0 and the fixed exclusions above.
The four substitutions add 117 model code lines, including their proofs.
The Lean exporter adds six lines for the registration check. The combined
increase is 123 lines. The specifications stay in place. The previous
assessment of 20 unknown groups and 10 prior losses carries forward.
No capability or essential guarantee is removed and no new points are claimed.

| Scope | Lean 4.36 base `9a5b16f3` | With substitutions |
| --- | ---: | ---: |
| Packages | 91,341 | 91,458 |
| Tests | 33,130 | 33,130 |
| Other maintained Lean | 678 | 684 |
| All maintained Lean | 125,149 | 125,272 |

### SQLite defaults and recorded clocks, 2026-12-24

From `7552a149`, scc 3.7.0 counts 241 more Lean code lines in packages
and 41 more in tests. The catalog reuses resolved expressions. The system
step now has a proof of clock independence for two empty writes. The
ordinary execution API retains its clock requirement. No baseline
capability was removed. See the [status](../../plans/20261224-expression-defaults.status.md).

### Referenced parents in DROP COLUMN, 2026-12-24

From `f9adb74e`, scc 3.7.0 counts 65 more Lean code lines in packages
and no change in tests. The new comparison and proofs keep both
foreign-key guarantees while allowing parent columns to shift.
See the [status](../../plans/20261224-schema-evolution.status.md).

### Generated columns in ADD COLUMN, 2026-12-24

From `d6267f41`, scc 3.7.0 counts 169 more Lean code lines in packages
and 33 more in tests. Row-dependent extension covers ordinary and
generated cells with the same preservation proofs. No baseline capability
was removed. See the [status](../../plans/20261224-schema-evolution.status.md).

### Schema families, 2026-12-24

From `87d1788f`, scc 3.7.0 counts 123 more Lean code lines in packages
and 20 more in tests. Slot identity and replacement add no new SQL
behavior. See the [status](../../plans/20261224-schema-family.status.md).

### Explicit schema reads, 2026-12-24

Relative to the schema family foundation, scc 3.7.0 counts 143 more Lean
code lines in packages and 33 more in tests. This reuses the query evaluator
and keeps the single-database runners. See the [status](../../plans/20261224-schema-family.status.md).

### Ordinary SQL across connection schemas, 2026-12-24

Against the read pilot at a579d4df, scc 3.7.0 counts 1,197 more Lean code
lines in packages and 68 more in tests. Session execution reuses local
statement semantics and validity proofs with a separate frame for reads.
The single-image resolution equations remain available to existing proofs.
See the [status](../../plans/20261224-connection-schemas.status.md).

### Private trigger execution, 2026-12-24

Against ordinary session SQL, scc 3.7.0 counts 939 more Lean code lines
in packages and 131 more in tests. One row engine carries nested writes
across slots. Its validity proof now covers every companion image.
The [status](../../plans/20261224-connection-schemas.status.md) records
the supported trigger and rename cases.

### Session journal and statement lifetimes, 2026-12-24

Against private trigger execution, scc 3.7.0 counts 455 additional Lean
code lines in packages and 63 in tests. One journal decision serves
both the single-image projection and session calls. The session runner
uses the existing schema plan for direct and cached execution.
See the [status](../../plans/20261224-connection-schemas.status.md).


### ADR 0025 and ADR 0026 acceptance evidence

The ADR25/26 count uses the same Nix-pinned scc 3.7.0 executable and the same
31 byte-identical historical exclusions as the baseline. Its revision, counter
hash, 1,458 tracked Lean file hashes and totals are retained in
`/nix/store/3136rk4i9jjkxf40fmm4lfdndyjw7qaf-lean-simplification-final-20261028`.
The maintained count includes 1,427 files: 1,176 package files, 249 test files
and two other files. Packages decrease by 1,323 lines, tests increase by 311,
and other code is unchanged. No maintained implementation was transferred to
embedded templates or an excluded location; the transferred-code adjustment
is zero. The 1,012-line reduction is about 1.15%; 42,018 more lines must be
removed to reach the goal. The goal remains ACTIVE.

The final audit retains **S01–S17 and M01–M13: 30/30**. Unknown and lost groups
are empty. Essential S01, S02, S03, S04 and S06 all remain; no loss is approved.
The [combined acceptance record](../../plans/20261028-proof-refactor-ci.status.md)
records final Nix full-suite, verdict, configured Nix, scheduled, documentation,
API-reference and affected-mutant acceptance. Its matched dependency report
verifies the shared proof routes and removed names. The separate CI task still
awaits hosted mutation measurements; it does not change this capability score.
The original-formula witnesses passed Nix at `53a346e1` before their redundant
copies were retired. Current unique arbitrary-limits, arbitrary-depth and
append value/fault/subtype checks remain. Passing tests alone does not establish
unchanged mathematical strength.

The fixed-group audit uses the following source and mathematical evidence,
matched to the final passing acceptance owners:

| Fixed groups | Retention evidence beyond test counts |
| --- | --- |
| S01, S12–S14, S16–S17 | SQL translation, SQL-file/freshness, cost collection, editor and checked-doc behavior keep their executable definitions. Import and native-artifact registration changes retain public instances and installed consumers. [Primitive ownership](../../plans/20261028-proof-primitive-imports.status.md) and the combined Nix record cover those boundaries. |
| S02–S03, S07, S11, M01–M05, M11–M13 | The 84 original endpoint formulas and raw/surface generic formulas retain independent atoms, saved databases, actual inputs and every execution branch. Resolver fields retain their separate premises. [Preservation](../../plans/20261026-preservation-context.status.md) and [resolver certification](../../plans/20261028-resolver-certificate.status.md) record the accepted witnesses and lasting clients; statement/row-engine semantics are unchanged. |
| S04, S10, M06–M10 | The 45 output and 17 source formulas remain derivable; four expression proof paths share reasoning and the context laws strengthen. Complete outputs, weaker resolver transports, arbitrary depth, faults and JSON subtype remain. [Query outputs](../../plans/20261028-query-output-facts.status.md), [source agreement](../../plans/20261028-source-agreement.status.md) and [expression congruence](../../plans/20261028-expression-congruence.status.md) record the exact boundaries; query/expression evaluators are unchanged. |
| S06, S08, S15 | Universal formula equivalences preserve all four execution relations, actual versus permitted results, branch end states and full versus scoped simulation. [Profile acceptance](../../plans/20261028-execution-profiles.status.md) retains independent singleton, bind and frame premises and the migration/application clients. |
| S05, S09 | Profile proof closing and actual-run refutation changed. The existing program, NOT-IN, alias and printed-proof cases preserve promised outcomes at their unchanged budgets and kernel certification. [Profile acceptance](../../plans/20261028-execution-profiles.status.md) records this scope; retention does not assert identical search heuristics. |

The [one-time Nix cost sample](../../plans/20261028-expression-congruence.status.md#final-nix-proof-cost-sample)
records nine final owners and 50 definition-body nodes. It separates body
elaboration from whole-file time; there is no comparable pre-migration timing
baseline or build-speed claim. This milestone closes when its reviewed records
are integrated and published with the task completion records.

ADRs and assigned tasks link here and state their expected contribution and
capability effects. Create implementation task/status files only at assignment.
Reuse existing acceptance tools. ADR25/26's temporary migration witnesses retire
after final acceptance as specified; unique semantic, premise and trust coverage
remains. This goal adds no permanent count gate, dashboard or test framework.

[adr25]: ../adr/adr-0025-compositional-preservation-proofs.md
[adr26]: ../adr/adr-0026-semantic-proof-boundaries.md
[adr22]: ../adr/adr-0022-database-validity.md
[surface]: ../../plans/20261024-adr17-guide-acceptance.status.md#capability-inventory
[subset]: ../semantic-subset.md
[profiles]: ../execution-profile.md

## 2027-01-01 · Shared SQLite domain

[Domain extraction](../../plans/20270101-sqlite-domain.status.md) moves five
concepts without duplicating them. The model and domain together have 76,305
Lean code lines across 500 files, up 47 from 76,258 across 495 model files
at `74e1d811`. The two entry points, shared helpers and separate row order
adapter account for the new files. The resolver, query language, execution
path and validity premises retain their scope. No capability is retired.

## 2027-01-01 · SQLite preparation

[Preparation](../../plans/20270101-sqlite-prepare.status.md), changes
`puoqzpxtuzuo` and `pzlntlmn`, adds a standalone frontend boundary and a checked handle.
The Nix count with scc 3.7.0 against P1 at `643efa63` rises from 131,715
to 132,158 code lines. Packages rise from 97,065 to 97,507, tests from
33,966 to 33,967, and other files stay at 684. These 443 additional lines
include the new interface and its proofs. The reference evaluator remains
in use. P2 retires no capability and makes no new capability claim.

## 2027-01-02 · SQLite execution and state

[Execution and state](../../plans/20270101-sqlite-execution.status.md)
adds an independent single-connection interpreter and the temporary
comparison proofs. Against P2 at `95f37aa7`, the Nix count with scc 3.7.0
rises from 132,158 to 132,975 code lines. Packages rise from 97,507 to
98,247, tests from 33,967 to 34,044 and other files stay at 684.
The 817 additional lines include the disposable bridge. The reference
retains its scope and remains the public execution path. No baseline
capability is retired or added.

## 2027-01-02 · SQLite cleanup

[Cleanup](../../plans/20270102-sqlite-cleanup.status.md) adds an
application, its guarantees and the disposable comparison with the
reference. Against P3 at `766cd4e9`, the Nix count with scc 3.7.0 rises
from 132,975 to 133,727 code lines. Packages rise from 98,247 to 98,854,
tests from 34,044 to 34,189 and other files stay at 684. These 752
additional lines leave the predictor and capability baseline unchanged.

## 2027-01-02 · SQLite reads

[Standalone reads](../../plans/20270102-sqlite-reads.status.md) shares
pure operators with the reference. Against P4 at `f5eb196f`, the Nix
count with scc 3.7.0 rises from 133,727 to 135,284 code lines. Packages
rise from 98,854 to 100,115, tests from 34,189 to 34,485 and other files
stay at 684. These 1,557 additional lines include the temporary comparison
theorems. The public predictor and capability baseline remain unchanged.

## 2027-01-02 · SQLite schema and writes

[Standalone writes](../../plans/20270102-sqlite-writes.status.md)
shares the row operations and schema changes with the reference.
Against P5 at `e82cdb29`, the Nix count with scc 3.7.0 rises from
135,284 to 136,322 code lines. Packages rise from 100,115 to 100,862,
tests from 34,485 to 34,776 and other files stay at 684. These 1,038
additional lines include the temporary correspondence proofs. The
public predictor and capability baseline remain unchanged.

## 2027-01-02 · SQLite application host

[Application host](../../plans/20270102-sqlite-host.status.md) shares
the public program type and its composition laws between the evaluators.
Against the P6 review follow-up at `f821fb57`, the Nix count with scc
3.7.0 rises from 136,382 to 136,741 code lines. Packages rise from
100,871 to 101,095, tests from 34,827 to 34,962 and other files stay
at 684. These 359 additional lines include the temporary correspondence
proofs. The default predictor and capability baseline remain unchanged.
