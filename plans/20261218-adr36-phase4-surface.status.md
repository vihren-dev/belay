# ADR 0036 Phase 4. Belay surface

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase4-surface.task.md) and
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).

## Initial inventory

The baseline contains 344 nested modules, Belay.lean, Belay/Sqlite.lean
and BelaySqlCheck.lean. The package lists modules explicitly in
packages/belay/lakefile.lean. The parent allowed directory cycles
in tests/test_concept_dag.py.

The first import analysis found that editor diagnostics are also used
to build statement contexts. The execution layer therefore needs these
diagnostics. In the parent, the static file syntax reached script
execution through a file elaborator import. The SQL literal syntax
and its elaborator also shared a file.

## Ownership and preservation

Static SQL forms are in Syntax. Script construction, database evaluation
and statement diagnostics are in Program. Claims contains the scan-plan
certificates used to establish last-output equivalence by sql_run.
Those certificates describe the result of a program. Check separately
owns candidate screening for counterexamples. Tactics supplies the
speculative proof-search budget that both sql_auto and Check use.
Check owns the default search hints, limits on candidate data, replay
and witness shrinking. The collector registers its handlers in
Belay.Sqlite.ProofCost. Its shared library metadata comes from Syntax.

The test in tests/test_concept_dag.py now rejects every directory
cycle. The previous list of permitted surface cycles is gone.
The proof-cost layer test checks the collector and the offline reader.

The existing Nix declaration target covers the model and its examples.
The separate surfaceDeclarationFingerprints target also covers the
surface and CLI. It uses the conflict checks in merge_libraries so
Lean can find modules in all three packages sharing the Belay prefix.
The initial compiled Nix inventory on the Phase 3a Codec tree contained
14,142 model declarations, 1,094 example declarations and 3,930
surface declarations. The D6.2 manifest must use the final Phase 3b
Codec parent.

The parent wrote the same theorem Sql.succeedsFrom_map in both
Programs/Reasoning/ProgramSuccess and Programs/Claims/SendStatementsSuccess.
The statements coincide. Claims/ProgramSuccess keeps the first proof
and the single declaration shared by the callers.

## Import checks

On 2026-12-19 the owner approved the D5.3 amendment. In an isolated
surface library, Lean 4.34.1 rejected `lake shake` because the files
are plain. Use compiled dependency data and focused Lake rebuilds
while retaining the plain-file boundary.

The compiled audit loaded the 132 surface modules, including the
library entry points and CLI, and read the direct imports in Lean's
module headers. It found 243 edges with an alternate path through a
different direct import, excluding implicit Init imports. Removing
those edges preserved the reachable surface modules for every root.
The focused checks cover Belay:leanArts, Belay:shared, BelaySqlCheck
and another audit of the rebuilt graph. The boundary tests are
test_concept_dag.py, surface_layers_test.py and
surface_proof_cost_layers_test.py.

Program/EditorMetadata owns table origins, name and parameter
information. Its direct consumers are Program/Names and
Program/ScriptTerms. The Lake manifest lists each library module
once in sorted order, including the opt-in proof-cost modules.

The Nix theoremDependencies report loaded all 632 selected library
modules. All 131 surface library sources matched the compiled report.
The Belay closure includes 125 of them. The checked documentation
guide and five opt-in proof-cost modules remain outside it. No
direct surface import was redundant through another selected
library module. The separate Lake check includes the CLI as well.

## Quotation scopes

The first comparison found six different definition bodies. Open
namespaces in merged files affected the lookup candidates saved in
Lean quotations. Sections restore the original scopes for the claim
and tactic elaborators. The succeeds notation now lives alongside
Succeeds in Claims/ProgramSuccess, before later laws introduce the
Holds namespace. These changes restored five matches. The sixth
difference in catalogDelete? was the private module path embedded in
the resolved quotation of deleteFacts. The comparison also found
30 generated names tied to their defining modules.

The focused behavior checks exercise success notation in
surface_success_test.py, the assertion fixtures in
surface_assertions_test.py, the tactics in surface_s6_automation_test.py
and compiled DELETE profiles in surface_select_sources_test.py.
Editor tests cover parameter information, origins, names and
corrections in surface_editor_test.py, surface_editor_origins_test.py,
surface_editor_names_test.py and surface_editor_corrections_test.py.

## Preservation against Phase 3b Codec

On 2026-12-19 the owner extended decision 16. The exporter identifies
generated tactic handlers by registered parser key and ordinal. It
recognizes label extensions and named and anonymous initializers from
Lean's tables. Only two registrations needed a module-dependent self
reference changed in the comparison. Those slots identify the trace
class initializer and the SELECT attribute initializer. In quotations
the comparison recognizes the resolved name of an authored private
declaration. It retains the private marker, user name and any projection
suffix. The referenced declaration is checked in its own right.

The parent is `0a26bb0bbdb3cd892e136818eb605023b3020803`.
Both Nix builds use the Phase 4 exporter and the package derivations
of the revision being measured. The parent inventory includes the
surface, so the model-only target cannot reproduce this comparison.
To replay the comparison, check out Phase 4 at `3291cbcee0e9`.
At that revision, build `surfaceDeclarationFingerprints` and pass
that output as `fingerprints` to `declarationPreservation` with
[the Phase 4 manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase4-surface-preservation.json).

The two Nix inventories are byte-identical across 19,166 declarations,
including 3,930 in the surface and CLI. The preservation check required
no exceptions. The other 15,236 rows match the original Phase 3b
Codec inventory byte for byte.

The focused exporter checks are test_declaration_fingerprints.py,
test_generated_fingerprints.py and test_surface_fingerprints.py.
The new plain-file fixtures distinguish moves from changes to the
initializer, the quoted private target and the tactic parser. Two
separate handlers for the same parser test ambiguous identities.

The [Phase 4 measurement](../docs/development/lean-simplification-goal.md)
includes the exporter and fixtures. The 129 nested modules have at
most 277 code lines. Across the maintained scope the net reduction
is 1,060 Lean code lines.

## Review

Claude reviewed the full change against Phase 3b Codec. The review
reported eight documentation issues. Seven modules now explain their
purpose. The SELECT automation record points to the current search
implementation in Tactics/Auto. The focused documentation check is
tests/docs_test.py. The reviewer could not inspect the parent files
or run scc directly. The Nix comparisons above cover the two source
trees and the pinned line count. The post-review count is unchanged.

## Fixture keyword collisions

The first Nix surfaceClaims run found two local proof names that
the merged imports parse as syntax keywords. ExecutionEquivalence
now names the two branches enabledBranch and disabledBranch.
MigrationPatterns calls the hypothesis commutation. The statements
and proof steps are unchanged. The focused checks are
test_execution_branches_and_wp and
test_migration_patterns_keep_original_domains_and_full_effects.

## Phase 3a rebuild measurement

ADR 0036 requested a full-model check of the pilot's incremental
rebuild projection. On 2026-12-19 an isolated Nix build used writable
copies of modelPackage and verifierConformance at Phase 3a Codec
`d93adc33646bc1ab76a7d636882810d20bdd238a`, with Lean 4.34.1.
It warmed the two packages, then repeated the following targets after
each edit, retaining the artifacts from the preceding run.

- In belay-sqlite-model run `lake build Belay.Sqlite.Model Belay.Sqlite.Model.Codec`.
- In verifier-conformance run `lake build VerifierConformance +ConformanceRunner:olean`.

Lake's list of built modules matched the changed modification times
of the 1,431 compiled .olean files in both trees.

| Successive run | Model rebuilt (1,409) | Conformance rebuilt (22) | Reused |
| --- | ---: | ---: | ---: |
| No change after warm-up | 0 | 0 | 1,431 |
| Proof of Ranked.canon_nil in Bags/CanonicalLaws | 1 | 0 | 1,430 |
| Hidden body of Ranked.canon in Bags/Canonical | 624 | 22 | 785 |

The proof changed `by rfl` to `by exact rfl`. The hidden definition
replaced `List.flatMap canonGroup r` with
`List.flatMap (fun group => canonGroup group) r`. The second edit
reached Query, Mutation and Execution as well as consumers in Bags.
The proof observation supports the pilot projection for that edit.
The hidden-body observation rules out assuming that every such change
stays within its concept. Neither edit is part of the production tree.

## Completion

The Nix rerun passed all 1,629 tests in 26 suites, including the
two corrected surfaceClaims fixtures and the four new boundary
and fingerprint tests. The frozen verdict across 62 corpora recorded
5,824 agreements, 2,102 unsupported cases and no disagreements.
All 56 scheduled checks and 103 host Nix tests passed.
