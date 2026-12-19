# ADR 0036 Phase 3b. Certificates status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3b-certificates.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D4 through D6 and the [Bags baseline](20261218-adr36-phase3b-bags.status.md).

## Progress

Certificates.Exec uses only Init for certainty decisions and bounded
search. FinderProposals imports Certificates.Exec and Bags.Exec.
Model.Finders exposes the candidate generators separately.

## Consolidation

Certificates.Exec owns the decisions and bounded search.
Certificates.DecisionLaws owns their guarantees. The finder stays
in FinderProposals. Query clients now import these owners and the
classifier imports only Certificates.Exec.

Lake shake had no suggestions. Focused checks cover certificate and
finder imports, the classifier, package roots and examples, the
concept graph, Lake configuration and documentation links. The
largest of the three files has 130 code lines under scc.

## Preservation

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3b-certificates-preservation.json) records
the Bags tip at `a4fbaecf`. Nix preserved all 15,236 model and example
declarations without exceptions. The Nix documentation inventory
checked all 7,762 authored entries. The dependency report loaded all
1,756 selected modules.

## PR review

The complete review against Bags found a reference to the old search
module in this record. The progress section now names the two executable
imports of FinderProposals.

## Verification

All 58 focused checks passed. The full run passed 608 source tests,
55 subtests and 1,625 tests in 26 Nix suites. The 62 frozen corpora
returned 5,824 agreements and 2,102 unsupported cases without any
disagreements. All 56 scheduled checks and 103 host Nix tests passed.
