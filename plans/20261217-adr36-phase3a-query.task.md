# ADR 0036 Phase 3a PR 5. Query

Created 2026-12-17. DONE 2026-12-18.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.1, D3, D4 through D6 and the Phase 3a boundaries apply.

## Observable behavior

Belay.Sqlite.Model.Query.Exec supplies query evaluation and certificate
checking without depending on writes, statement execution or certificate
search. Belay.Sqlite.Model.Query also supplies the laws for these operations.
Query/Finders remains available through Belay.Sqlite.Model.Finders alone.
A proposed certificate must still pass its checker.

The same queries produce the same possible results and errors, including
ordered and unordered inputs, ties, NULLs, aggregate overflow, windows,
compound queries and correlated subqueries. Readiness and calm checks
retain their decisions. Integrity and foreign-key pragmas return the same
rows. Existing Lean clients keep the names, types, computations and axioms
of query definitions and proofs.

## Verification

- The compiler import graph, theorem dependencies and concept DAG check
  the executable boundary under D4.2. The finder import tests cover
  isolation from the model and its proofs. Package, ownership, example
  and documentation checks cover the new paths. Lake shake checks imports.
- The D6.2 preservation manifest compares against the completed Resolution
  PR. Every exception has a reason in the status file. No law is deleted.
- Query claim consumers compile with the same formulas and axiom checks.
  The full suite, host Nix checks and scheduled checks pass. The judge
  reports no disagreements across the frozen corpora. Each affected
  mutant test selected by name still detects its change of behavior.

## Boundaries that need care

Query.results, Query.blockMeaning and ExpressionRoot.answer live in
different directories. Recursive subquery evaluation and readiness share
code with Schema/Dispatch. QueryRun.error uses ExecutionError, now in
Query/Calm/ExecutionError.lean. Database.checkRows and Database.foreignKeyCheckRows
use row and constraint checks also needed for writes. The declaration
dependencies determine which parts belong below Mutation and Execution.
The finder tests identify searchers by path. Existing coverage and mutant
tables also refer to source paths. Phase 3b owns file consolidation.
