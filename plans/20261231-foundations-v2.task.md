# Foundations v2 • 2026-12-31

Status DONE

The owner requested completion of the Foundations v2 design and library on
2026-12-31. The motivating SQLite problem is a planner that may expose
different results for the same public bindings. Claims must cover all
permitted behaviors while replay can retain selected decisions. The
[execution contract](../packages/belay-foundations/spec/semantics-v2.md)
defines what to preserve across recursive evaluation and concurrent work.
The [two-read client](../tests/foundations/FoundationTests/Boundaries.lean)
demonstrates why the existing fixed-world interpretation alone is insufficient.

One ordinary Lean program must admit fast direct execution with a fixed world,
relational interpretation with hidden choices, and an implementation proof.
A client must be able to share a commitment or issue a fresh request, including
across a pause, without coordinating a global counter. A different number of
requests in a sibling scope must leave this scope's addresses alone.

A client must be able to sequence finite and resumable computations, define a
guarded loop, stop or resume at a checkpoint and interleave two tasks. Complete
runs must distinguish termination, gaps and divergence. Theorems must specify
which observations support substitution, what replay preserves and why finite
safety does not imply progress.

The package and independent clients must build without Mathlib. The focused
Foundations checks must exercise mixed uncertainty, addresses, guarded
recursion, composition and observation boundaries. Existing Relational users
and SQLite capabilities must remain intact. No SQLite migration is in scope.

The existing Core, App, Choice, Contract and Replay modules govern compatibility.
Keep the direct interpreter and the light import. Do not equate implementation
soundness with coverage, consumption budgets with semantic gaps, uncorrelated
marginals with joint evidence, or matching returns with scheduling equivalence.
