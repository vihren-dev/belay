# ADR 0036 Phase 3b. Query status

Created 2026-12-18. IN PROGRESS.

See the [task](20261218-adr36-phase3b-query.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Resolution](20261218-adr36-phase3b-resolution.status.md).

## Progress

Checked Calm and Finders against the Query import graph.
The readiness permutation laws depend on nested demand. Keeping
them separate from the basic readiness laws avoids a cycle.

Combined 280 source modules into 100 files. The Exec entry point
stays separate. The two Finder modules stay outside the Query
entry points. The compiled check includes Model.Finders.

The merged BlockDemandLaws shares one set of variables for the
relation and evaluation contexts. A statement-context simp lemma
now reaches PermittedLaws. The proof of permittedOn_sound excludes
that rewrite locally so the original aggregate lemma still applies.

Removed the unused NestedCertificate import from OperandReadiness.
QueryEvaluation uses Bags.Ranked.tieGroups. NestedQuery uses
Query.expressions from Resolution. Retained the two direct Exec
imports for these references.

ReadyQueryOutputLaws also restricts that simplification to keep the
context in the source hypothesis.

The statement context equations now have a separate file from the
correlated subquery laws. The structural consumer needs the former
without importing the latter's dependencies on compiler attributes.
This brings the grouping to 101 files plus Exec.

## Focused checks

The largest group, SourceOccurrenceAgreementLaws, has 296 code
lines under scc 3.7.0. The checks cover Query and Finders, Lake
shake, the concept graph, package imports, Lake configuration,
model examples, documentation and the neutral structural consumer.

The conformance source list now reads only the original LiteralData
block from RowChecks. The other declarations in that file implement
integrity checks and foreign-key lookups.

## Preservation

The [manifest](adr36-phase3b-query-preservation.json) records the
Resolution tip at `b8ea695b`. Nix preserved all 15,236 model and
example declarations without exceptions. The Nix documentation
inventory checked all 7,762 authored entries. The dependency
report loaded all 1,136 selected modules.
