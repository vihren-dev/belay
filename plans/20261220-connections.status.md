# Sequential connections status

Created 2026-12-20. DONE. See 20261220-connections.task.md and
ADR 0036. Base sqlite-autoincrement. Relevant modules are Execution/State,
Execution/Dispatch, Program/Monad and Frontend/Grammar/Writes.
During development we ran two and three Tcl handles on one file in the
SQLite 3.51.0 testfixture. These were manual probes. SqliteProgramRuns
checks the corresponding expected values in Lean. The native comparison
is external to this repository.

A. SqliteSystem stores file images and private handle state. SystemStep
lifts every execution. SystemLaws proves projection, pending privacy and
independence. SqliteProgram runs ordinary Sql programs on selected handles.
Checks for this change include dev-build, dev-verdict, and the external
consumer SqliteProgramRuns in the Nix surfaceAutomation suite.

B. FileAccess records rollback-journal access separately from the saved
database. SystemStep uses resolved queries and writes to request access.
An unlocked deferred handle follows intervening commits. A busy explicit
commit holds pending access until a retry or rollback. The text frontend
preserves the BEGIN mode. The syntax codec still accepts ordinary BEGIN.
SqliteProgramRuns exercises contention, visibility, close and retry.

The focused checks include syntax_mapping_test and SqliteProgramRuns.
The Nix shell's scc 3.7.0 count is 124,969 maintained Lean lines against
124,565 at sqlite-autoincrement. Packages account for 91,185 (+314),
tests 33,106 (+90). No maintained file exceeds 350 code lines.

Refinement. SystemStep lists each resolved statement class explicitly,
so new statement forms need an access decision. The execution profile
now separates the existing script proof assumptions from programs that
use multiple handles. The focused check is SqliteProgramRuns.

Review. Clarified the task's relationship to ADR 0036 and the origin of
the native observations. Diagnostics identify the file or handle.
SqliteProgramRuns now includes blocked implicit commits. To repeat the
probe, use two connections to the same file with default settings.
Create t(x INTEGER PRIMARY KEY) and insert 1. On the first handle run
BEGIN and SELECT * FROM t. On the other run UPDATE t SET x=0 WHERE 0,
INSERT INTO t VALUES(2), then INSERT OR FAIL INTO t VALUES(3),(1).
Check sqlite3_errcode after each statement. All three return SQLITE_BUSY,
including the zero-row update. The second handle sees last_insert_rowid()
equal to 3 and both change counters equal to 0.

DONE. Nix verification on e1419e48 passed. Reports are build/nix-tests-pr,
build/nix-tests-full (including surfaceAutomation and nativeImport),
build/test-results/nix.xml (114 host tests), build/nix-tests-scheduled
and build/verdict/counts.json. The locked judge counted 5,853 agreements
and 2,073 unsupported cases across 62 corpora. The initial parallel run
failed in model and frozen. Both suites passed unchanged under lower
load and the subsequent full run passed.
