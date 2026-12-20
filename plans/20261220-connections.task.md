# Sequential database connections

Created 2026-12-20. In progress.

A Lean program can open, use and close multiple SQLite connections in
sequence. A private memory database belongs to its handle. Files retain
committed contents when closed. Counters and settings belong to a handle.
An existing single-connection program can run on a selected handle.
All permitted successors retain coherent database and connection states.

For the default rollback journal, transactions can overlap. Deferred
transactions take a snapshot at database access. Immediate and exclusive
transactions reserve the appropriate access at BEGIN. A write with no
changed rows still needs write access. Other connections see committed
data. Busy responses keep the correct transaction and permit retry.
A rollback or close discards private writes. Keep WAL, shared cache,
parallel calls, and external processes outside the supported fragment.

This task specifies the new system and program interface. Use the module
boundaries of ADR 0036 for the model, text frontend and public API.
The old BEGIN translation erases access mode. SqlState.snapshot alone
cannot distinguish deferred and reading transactions. Reuse the statement
evaluator and its alternate successors. Preserve existing single-connection
behavior and the historical syntax encoding for ordinary transactions.

Check isolated databases and lifetimes, two and three handles, transaction
visibility and contention, modes and retry against SQLite 3.51.0 behavior.
Check single-connection agreement, independence and isolation with Lean
laws. Include public examples, existing conformance checks and external
consumer checks. No change to the locked judge or native oracle.
