# M6 SQLite schema evolution

In progress. Extend the supported scalar domain of CREATE TABLE generated
columns to ADD COLUMN. Maintain logical row values under column affinity,
including dependencies, virtual and stored columns, old rows, later writes,
indexes and snapshot import. Honor SQLite 3.51.0 constraint ordering,
storage class checks and atomic failure. Keep the existing restrictions on
loops, fallible functions and external state. Existing row-dependent
checks and ordinary defaults must keep their behavior.

DROP COLUMN must allow referenced parents. Preserve key selection across
column shifts, including self references, rowid, composite and implicit
keys, unique indexes, collations, actions, and missing or mismatched
parents. Distinguish invalid schema edits from later DML errors. Maintain
the separate row and schema guarantees in ForeignKeyDdlLaws and
DropColumnDatabaseLaws. Generalize the existing extension proofs in
Mutation/Ddl. Keep ADR 0036 dependencies and the ordinary execution API.

Check with native differential SQL, Lean examples, native import and
frozen conformance. Exercise populated and empty tables, NULLs, STRICT,
CHECK ordering, indexes, key actions, disabled enforcement and rollback.
Combine alter3-9.5 to 9.7, gencol1-2, alterdropcol-5.1 and fkey2-9.2
evidence with native cases for combinations absent from those tests.
