# P2 · SQLite frontend and preparation · 2027-01-01

Status on 2027-01-01. DONE for the P2 preparation contract.

The text package can translate SQL and exchange statement syntax with only
the shared domain and the parser. The existing surface and prediction
routes keep their behavior. The codec preserves the wire format.

The independent SQLite package prepares the shared syntax. It retains
source identity, resolution inputs, occurrences, diagnostic paths, and
the resolver's proposed state. Name resolution can return a prepared
statement, a modeled error, or a restriction. No branch changes the
database. Erasing evidence recovers the complete original traced result.
Binding validation applies to every use. A change to the context or
resolution state forces fresh preparation. Reuse and fresh preparation
agree for every downstream observation, including errors.

## Acceptance

Check the text and preparation packages in isolation. Kernel-check
erasure, evidence consistency and reuse on all branches. Exercise the
existing translation, parameter and refusal cases and compare the locked
verdict. Use the VM belay-harness catalog for new SQL workloads. Keep the
reference prediction path unchanged. Check package dependencies, public
documentation, and the PR baseline before handoff.

Resolution in BelaySqliteDomain uses a trace even on failure. Written
expressions can differ after they resolve to the same term. Keep the
identity used for aggregate decisions, nested scopes and insertion.
A prepare error inside a successful resolution differs from a restriction.
The predicted catalog is separate from the state supplied at execution.
