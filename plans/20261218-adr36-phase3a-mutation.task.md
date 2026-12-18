# ADR 0036 Phase 3a PR 6. Mutation

Created 2026-12-18. IN PROGRESS.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.1, D3, D4 through D6 and the Phase 3a PR boundaries apply.

## Observable behavior

Belay.Sqlite.Model.Mutation.Exec supplies the write, schema change,
foreign key and trigger computations without importing statement
execution, certificate search, codecs or conformance. The Mutation
module also provides their laws. Clients retain the same names,
types, computations and axiom dependencies.

Given the same database, expressions, parameters and query results,
INSERT, INSERT SELECT, UPSERT, UPDATE, DELETE and RETURNING produce
the same rows, rowids, counters, errors and database effects. Foreign
key actions and triggers preserve their ordering, recursion limits,
constraint checks and failure effects. Schema changes preserve the
same catalog, stored SQL, generated values, existing rows and validity
guarantees, including column backfills and rewrites.

## Verification

- The compiler import graph and theorem dependency report establish
  the D4.2 executable boundary. Lake shake, the concept DAG, public
  documentation, package ownership, finder isolation and example
  checks cover the module interfaces and the moved files.
- The D6.2 preservation manifest compares with Query. Every prior law
  remains present. The status file accounts for all allowed differences.
- Model examples and surface claims exercise writes, DDL, foreign keys
  and triggers, including failures and preservation of unaffected rows.
  The full suite, Nix host checks and scheduled checks pass. The judge
  reports no disagreement on the frozen corpora. Each affected mutant
  test selected by name still distinguishes its changed rule.

## Boundaries that need care

Schema/Triggers/TriggerRun.lean uses a nested run for writes inside
a trigger. Schema/ForeignKeys/ForeignKeyPhases.lean and
Schema/Writes/UpsertRun.lean share row and constraint operations.
Schema/Columns/Database.lean connects catalog changes to stored rows.
Query already supplies the read-only integrity checks. Proofs about
connection transitions and scripts belong to Execution even where
they currently share a file with write operations. The declaration
dependencies distinguish those cases. Phase 3b owns file consolidation.
