# CTAS storage and admission in SQLite 3.51.0

This specification applies to the SQLite materialization required by
[ADR 0037, D10 and D15](../adr/adr-0037-nondeterministic-execution.md).
It records the approved M7.2 storage decisions. The contract applies to
each concrete successor of a query, including every completion of a
delayed rowid assignment.

## A representation that survives a copy

Consider this program.

```sql
CREATE TABLE x AS
  SELECT CAST(1 AS INT) AS a, 3 AS b UNION ALL SELECT 2.0, 4;
SELECT a, typeof(a) FROM x ORDER BY b;
UPDATE x SET b = 5 WHERE b = 4;
SELECT a, typeof(a) FROM x ORDER BY b;
```

The NUM column initially contains INTEGER 1 and REAL 2.0. Updating
only b changes the second a to INTEGER 2. These values compare equal
numerically. A client inspecting the storage class distinguishes them.

Keep ordinary Value.store and its idempotence law. A flexible numeric
write keeps the bits of a REAL, including negative zero, and applies
ordinary NUMERIC affinity to every other input. Prove idempotence and
admission of both write paths. The temporary conversion belongs to
the creation plan. The permanent declaration is NUM. Do not retain a
creation history in a database cell or table.

## Admission

A cell is normalized when ordinary storage fixes it. A cell is stored
when it is normalized or is a REAL in a column with NUMERIC affinity.
Use affinity, since a raw transfer can carry this representation into
a column declared DECIMAL. Keep well-formedness, rowid, width, alias
and constraint checks separate. Preserve the existing guarantees for
all other affinities.

Use storedness in admission, executable checks and native import.
Require normalization when the conclusion needs representation identity.
For foreign keys and comparisons, distinguish numeric equality from
representation equality. Prove preservation for all modeled transitions.
Do not promote a missing proof to an assumption about initial databases.

## Writes and access paths

An ordinary INSERT applies the target affinities. UPDATE and the update
arm of UPSERT normalize the whole written row, including unassigned cells.
Leave unmatched rows alone. Preserve untouched representations through
schema edits that keep them in SQLite. Retain the syntax relevant to
raw record transfer and implement the SQLite 3.51.0 eligibility checks,
including the runtime check of destination emptiness when required.
Explicit projections and destination column lists force ordinary storage.

A covering index can retain an earlier representation after a table
rewrite. Use derived index contents only when they suffice. Otherwise
report incomplete coverage, including during import. Do not offer
arbitrary choices between table and index values. Independent persisted
index contents belong to a separate milestone.

## Evidence

Compare with native SQLite 3.51.0 for mixed INTEGER and REAL compounds,
ordinary writes, unrelated updates, UPSERT, unchanged rows, schema edits,
raw transfer and its fallbacks, reopen, signed zero and stale covering
indexes. Exercise the storage laws on every value constructor. Include
negative admission cases. Keep an executable regression for each
observable behavior. Verify both the storage class and the value.
The end-to-end gate remains a continuous backup, restore and read
history with empty and populated data.
