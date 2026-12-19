# ADR 0036 Phase 3b. Mutation status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3b-mutation.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Query](20261218-adr36-phase3b-query.status.md).

## Progress

Checked candidate DDL and trigger groups against the Mutation
import graph. Kept the trigger evaluator and its laws separate.

Combined 174 source modules into 58 files. The Exec entry point
stays separate. TriggerRunLaws and ForeignKeyCounterLaws remain
distinct because the foreign-key counters use the trigger evaluator.

The former InsertWriteCounterLaws file explicitly closed its public
section. The merged InsertCounterLaws now keeps that section open
through the final theorem. The INSERT parameter proofs exclude the
empty-context rewrite, as in Query.

DerivedColumnTableLaws now keeps the structural argument separate
from TableExtensionLaws. This avoids compiler attributes in the
structural consumer.

The conformance source list reads the LiteralData namespace from
LiteralDomain. This excludes the source-production and database
types in the same file.

InsertProductionLaws imports StatementContextLaws directly for the
parameter equations. DerivedColumnTableLaws keeps Query.Exec for
evaluation definitions at the concept boundary.

## Local development notes

ReplaceSelectionLaws is the largest group at 300 code lines under
scc 3.7.0. Local checks cover the Mutation build, Lake shake,
the structural consumer, concept graph, package imports, model
examples, Lake configuration and documentation.

## Preservation

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3b-mutation-preservation.json) records
the Query tip at `b1006877`. Nix preserved all 15,236 model and
example declarations without exceptions. The Nix documentation
inventory checked all 7,762 authored entries. The dependency
report loaded all 1,020 selected modules.

## Review

The review against Query found six issues. Two proof records and
two surface fixtures now name the current files. UpdateMutationLaws
has a module guide. LiteralDomain defines the failure and production
types before a single Resolved block for the INSERT source operations.

## Source checks

The INSERT query guard now locates Statement.collectsSource within
the Resolved namespace. The fully qualified Lean declaration and
the transformation are unchanged. The focused guard check covers
the source spelling required by the conformance registry.

## Verification

All 1,625 tests in the 26 Nix suites passed. The verdict over 62
frozen corpora recorded 5,824 agreements, 2,102 unsupported cases and
no disagreements. All 56 scheduled checks and 103 host Nix tests passed.
