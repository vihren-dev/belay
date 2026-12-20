# Sequential connections status

Created 2026-12-20. In progress. See 20261220-connections.task.md and
ADR 0036. Base sqlite-autoincrement. Relevant modules are Execution/State,
Execution/Dispatch, Program/Monad and Frontend/Grammar/Writes.
The pinned SQLite fixture distinguishes deferred from reading, acquires
write access on an empty update and blocks new readers after a busy commit.
