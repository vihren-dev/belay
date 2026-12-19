# Automatic keys status

Created 2026-12-19. In progress. See [task](20261219-autoincrement.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md),
SQLite 3.51.0 insert.c and test/autoinc.test. Base #576.
Relevant modules include Resolution/Select/Sources, Catalog/DatabaseData,
Mutation/Writes/RowEngine, Execution/Dispatch/WriteExecution and Check/ReplaySchema.

The catalog projection resolves the two table-name reads as ordinary
unordered queries. S6RulesNegativeCertificates covers the boundary
between a table-only query and an unfiltered schema read.

