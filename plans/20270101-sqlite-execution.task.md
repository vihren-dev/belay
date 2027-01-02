# SQLite P3 · Execution and state · 2027-01-01

Status. DONE on P2. The SQLite production specification v1 is in the
shared workspace at `research_notes/belay-foundations/sqlite-design/Production/README.md`.
It requires one finite statement program with direct and relational
interpretations. Execution owns the actual successor. A prepare
prediction never commits data. A stale handle and fresh preparation
give the same execution. SQL errors deliver replies and advance time.
Support gaps preserve the attempted request without inventing a reply.

Single-connection state distinguishes an open transaction from an
idle connection even when both images coincide. Publication preserves
the reference counter, setting and error rules, including failed writes.
Time and choices remain consistent across dependent observations.
A correspondence rule lifts matching transitions to finite adaptive
clients, including incomplete steps and their supported alternatives.

Acceptance covers transaction controls, errors, clock, counters, replay,
shared decisions, gaps and dependent continuations. Check examples against
the reference where their scope overlaps. Keep the bridge separate from
the shipped engine. Measure implementation and proof reuse separately.
Rerun the P2 expression and table-rebuild proofs at their original limits
and check proof costs before full verification. Keep the production
predictor on the reference path. P4 owns the complete public cleanup
client. P5 and P6 own general reads and writes.
