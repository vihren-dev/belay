# P4 · A verified session cleanup client · 2027-01-02

In progress. The production SQLite acceptance contract C1–C6 requires
one independently usable client over the permanent engine and an isolated
comparison against the reference. The alphabet contains BEGIN, COMMIT,
ROLLBACK, COUNT and DELETE over sessions(revoked_at INTEGER), using
either fixed NULL polarity. A valid starting table may have arbitrary
legal distinct rowids in any insertion order and nullable integer cells.
Execution takes its rows and preparation from the live database.

Check real text translation, successful resolution in every reachable
state, both predicates, exact survivors and counts, saved images,
counter publication, errors and host position. Prove adaptive client
correspondence on the whole alphabet. Separately prove the committing,
dry run and retry contracts through the permanent interface. The old
engine must remain outside that proof. Preserve the reference predictor.
Keep the schema description distinct from DDL execution.

Check 24 real traces against the old model and independent native
recordings from the central harness. Include prefix state and reject
a wrong survivor, missing error, lost snapshot and reset counter.
Check axiom and package separation, reuse and the existing proof budgets.
