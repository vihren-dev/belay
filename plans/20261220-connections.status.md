# Sequential connections status

Created 2026-12-20. In progress. See 20261220-connections.task.md and
ADR 0036. Base sqlite-autoincrement. Relevant modules are Execution/State,
Execution/Dispatch, Program/Monad and Frontend/Grammar/Writes.
The pinned SQLite fixture distinguishes deferred from reading, acquires
write access on an empty update and blocks new readers after a busy commit.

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
The Nix shell's scc 3.7.0 count is 124,957 maintained Lean lines against
124,565 at sqlite-autoincrement. Packages account for 91,185 (+314),
tests 33,094 (+78). No maintained file exceeds 350 code lines.

Refinement. SystemStep lists each resolved statement class explicitly,
so new statement forms need an access decision. The execution profile
now separates the existing script proof assumptions from programs that
use multiple handles. The focused check is SqliteProgramRuns.
