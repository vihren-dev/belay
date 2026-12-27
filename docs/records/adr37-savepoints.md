# Concrete SQLite savepoints

Proposed for owner approval, 2026-12-27. This is S4A of the
[ADR 0037 migration](adr37-migration.md). Implement and verify the
ordinary transitions before [symbolic transport](adr37-components.md#7-versions-and-transactions).
Target SQLite 3.51.0 with the current rollback journal, sequential
connections, MAIN and private TEMP.

## Scope of approval

Support arbitrary finite nesting in SQL scripts, connection programs and
prepared statements. Keep existing limits on other SQL, storage modes and
interleaved cursors. In particular, retain the
[ADR 0022](../adr/adr-0022-database-validity.md) restriction on writes
that check initially deferred keys. See the separate obligations below.
No new journaling mode, attachment API or incremental BLOB API is needed.

## Operations

Accept the grammar in SQLite `src/parse.y` through the text frontend,
SQL literals and the statement API.

```sql
SAVEPOINT name
RELEASE [SAVEPOINT] name
ROLLBACK [TRANSACTION [transaction_name]] TO [SAVEPOINT] name
```

Ignore the optional transaction name for target selection. Decode the
savepoint name as SQLite does for `nm`. Preserve spaces and empty names.
Match ASCII letters without regard to case. Preserve other bytes.
Allow repeated names. Look up the newest matching frame **at execution**.
For example, prepare `RELEASE x` before `x` exists, open two frames named
`x`, then execute, reset and execute the same prepared statement. Each
execution removes a different frame. A missing target gives SQLITE_ERROR
(1) even outside a transaction. Preserve the stack and data on this error.

| Operation | Effect on success |
| --- | --- |
| BEGIN | Open an unnamed root with the requested lock mode. Preserve the existing error for BEGIN inside a transaction. |
| SAVEPOINT n | Save the visible images. In autocommit, open a named transaction root with deferred access. Otherwise push an inner frame. |
| ROLLBACK TO n | Restore the target images. Remove all younger frames. Retain the target, its original images, older frames and transaction locks. This also applies at a named root. |
| RELEASE n, inner | Discard the target and younger frames. Keep current data, locks and the transaction. This applies even to the last name under BEGIN. |
| RELEASE n, root | Attempt the same publication as COMMIT. On success discard all frames and return to autocommit. |
| COMMIT or END | Commit through every frame, however the transaction started. |
| ROLLBACK | Restore the root and end the transaction. A transaction-aborting conflict also clears every frame. |

All successful controls report zero statement changes. They preserve
`changes()`, `total_changes()` and `last_insert_rowid()`. Restore
`sqlite_sequence` with its database. Preserve connection settings, clock
and parameter allocation, statements and knowledge from earlier replies.
Retain existing ABORT and FAIL effects, including retained partial writes
on FAIL. A statement error that leaves the transaction open preserves its
whole stack. Closing a handle discards its uncommitted images.

## Representation and ownership under ADR 0036

- **Forms and text** own the control forms and grammar. Use one operation
  with three actions and a name. Keep the existing plain ROLLBACK distinct.
  Update the codec, diagnostics, literal forms and public statement examples.
- **Resolution** owns the resolved control and catalog projection. Provide
  a generic transaction structure and pure stack operations here so that
  Execution can instantiate them with storage. Define an optional active
  transaction with one root (optional name) and a newest-first list of
  named inner frames. Each frame has a saved image and identity. Allocate
  a fresh identity on push, independent of the SQL name. Do not rewind
  allocation on rollback. Scope identities to a handle lifetime. Mapping
  images to catalogs preserves frame identities and order. Retain the name
  in compiled code. Recompute the control effect against the current stack.
- **Execution** replaces the optional saved storage in `SqlStateData` with
  the transaction structure. Derive the root snapshot for persisted results
  and autocommit from this structure. Keep the actual continuation, including
  all inner frames, through pending errors. An outcome with only the root
  and visible images cannot reconstruct that continuation. Apply controls
  once to the complete schema collection. Project local statement operands
  as needed. Do not rebuild other schemas from the MAIN projection.
- **Execution dispatch** uses the actual control result for journal access,
  schema invalidation and publication. A static `Statement.commits` test
  cannot classify RELEASE. Distinguish inner release, rollback to a frame,
  full rollback, attempted commit and successful publication. Return the
  affected frame identities from the same pure operation for S4B.
- **Public surface** exposes controls through existing SQL and session
  operations. Keep frame storage private. Update the savepoint entry in
  [ADR 0017](../adr/adr-0017-user-surface.md). A helper that uses a
  savepoint must account for caller names and cleanup errors. The primitive
  operations suffice for this stage.

## Visibility, errors and lifetimes

A deferred root or a TEMP write need not acquire MAIN. When an unlocked
handle sees a peer commit, refresh MAIN in its visible image and **every**
saved image. Preserve each TEMP image. Once MAIN is acquired, respect
the held access. Publish only committed MAIN changes. A busy outer release
(5) preserves all frames and writes for retry and the pending lock where
required. ROLLBACK TO can still use an inner frame. It does not release
that lock. Missing names and inner releases bypass commit contention.

Restore catalog data, rows, indexes and trigger definitions together.
Schema generations and cache validity follow SQLite invalidation rules.
A rollback to a savepoint after transactional DDL can expire statements
even when the DDL preceded the target. Preserve the transaction's schema
change indication. Rebind TEMP triggers when schemas reload. Check
prepared v1 errors and v2/v3 reprepare against the restored schemas.
An inner release alone leaves a pending reader usable.

SQLite `src/vdbe.c`, `OP_Savepoint`, checks for an active write before
opening a frame and after name lookup for RELEASE. Both give BUSY.
ROLLBACK TO has no such blanket check. A read cursor on a table can
continue after data-only rollback and can receive SQLITE_ABORT_ROLLBACK
(516) after DDL. Buffered RETURNING rows can survive rollback even when
their writes disappear. At the granular S5 boundary, require a proved
cursor rule or an explicit gap for unsupported interleavings. Never infer
completion or discard remaining rows from a control reply.

### Deferred obligations

Immediate keys use existing rules. With enforcement off, deferred
declarations do not block writes. With enforcement on, keep the current
explicit restriction for affected direct and indirect writes. Check
this boundary with tests. An unsupported prefix cannot certify a later
release. This proposal does **not** add deferred foreign key evaluation.

Removing that restriction requires statement and transaction accounting
across actions, triggers, failures and settings. SQLite saves both deferred
violation counters on push, restores them on ROLLBACK TO and permits an
inner release with outstanding debt. Check debt before attempting an
outer commit. A failure (SQLITE_CONSTRAINT_FOREIGNKEY, 787) preserves
all frames, including younger ones, for repair or rollback. A final scan
alone cannot distinguish pre-existing violations from new obligations.
Require these laws and `fkey2.test` group 2 cases 20–60 before claiming
that extension.

## Acceptance

Prove nearest-match selection, rollback retention and repeatability,
release through the target, preservation on failed lookup and busy
release, and catalog projection through the stack operations. Lift the
laws to actual script and session execution. Prove that persisted data
comes from the root while pending, TEMP stays private, and successful
publication refreshes eligible peers. Preserve existing non-savepoint
claims. Run the affected model, surface and native conformance suites.

Compare Belay observations **and successors** against pinned SQLite.
Use these upstream cases and focused variants in the existing test suites.

| Source in SQLite 3.51.0 | Required check |
| --- | --- |
| `savepoint.test` groups 1, 2 and 8, `savepoint6.test` | Autocommit, quoted and repeated names, nested release, repeated rollback and missing targets. Exercise a prepared RELEASE twice. |
| `savepoint.test` groups 3 and 5.4 | Retain locks on rollback. Block an outer release with a peer reader, roll back to an inner frame, end the reader and retry. |
| `savepoint.test` groups 4 and 11 | Restore dropped and recreated objects, indexes, prepared queries and TEMP trigger bindings. |
| `savepoint.test` group 12 | Compare OR ROLLBACK with ABORT and FAIL. Inspect counters and the next automatic key. |
| `savepoint7.test` groups 1 and 2, `savepoint.test` group 5 | Verify the supported cursor cases and explicit gaps. Include DDL before the inner frame and a data-only control case. |
| `fkey2.test` group 2 | Distinguish current support limits from a constraint failure. Test enforcement on and off. |

Also open a named root, write TEMP, push an inner frame and let an
unblocked peer insert into MAIN. Roll back to the inner and then the outer
frame. Both must see the peer insert. Only the first sees the TEMP write.
Require the same results through direct and prepared controls.
