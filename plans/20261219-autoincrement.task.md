# SQLite 3.51.0 automatic keys

Created 2026-12-19. In progress. Native import checks pending.

The first 35 SQL calls of autoinc.test through autoinc-2.14 must remain
checkable across reopen, including the table-name read from sqlite_master
(or sqlite_schema), both prepare errors and the final row (235, 1).
Expose the table names in the catalog without inventing root pages or SQL.

Support INTEGER PRIMARY KEY AUTOINCREMENT, both primary-key forms,
conditional creation and native errors. Preserve the ordinary rowid path.
The sequence is an internal typeless rowid table visible to queries.
It survives deletion and the last drop. Rename and drop maintain entries.
An empty table after deleting 44 must expose 44 and allocate 45 on
INSERT DEFAULT VALUES RETURNING id, including after replay or restore.
Test multiple tables, explicit and NULL ids, multi-row and query inserts,
conflict behavior, changes and last rowid, UPDATE, rollback and SQLITE_FULL.
Prove the allocation bound and the effect of deletion on the mark.
Keep automatic keys with triggers or DO UPDATE, direct sequence changes,
temporary and attached databases and schema tampering outside this scope.

ADR 0036 separates Forms, Catalog, Resolution, Query, Mutation and Execution.
Keep the running mark in the row engine until outer success. FAIL can keep
rows without publishing the mark. Preserve native declaration order and
avoid replaying forbidden system DDL. Test through Lean examples, native
conformance and the private consumer's unchanged recorded streams.

Native import must preserve the sequence table in catalog order, including
an empty table whose owner was dropped. Require valid distinct owners
and nonnegative marks. Check the deleted key 44, next key 45 and refusal
of a negative mark through the public external consumer.
