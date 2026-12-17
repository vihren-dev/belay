# ADR 0036 Phase 3a PR 3. Forms, Catalog and Expressions

Status: DONE. See the [verification record](20261217-adr36-phase3a-forms-catalog-expressions.status.md).

Created 2026-12-17. [Architecture and acceptance rules](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.1, D3.3, D4, D5, D6 and decision 16 apply.

## Observable boundaries

The SQLite model exposes Forms, Catalog and Expressions as separate concepts.
All three use Lean modules. Definitions keep their Lean names and their
computations. SQL programs, user proofs and the conformance classifier retain
their results. The only file splits separate concepts or their executable
and proof dependencies. Phase 3b owns file consolidation.

- Forms contains unresolved syntax, rewrite edits, catalog-independent resolved
  expressions, queries, policies, pragma forms and their structural traversal
  predicates. It can use Values. Catalog constraints can refer to an expression
  without importing evaluation.
- Catalog can use Forms and Values. It contains database and schema data and
  pure row and key constraints. A check that runs a query or a schema transition
  belongs above this boundary.
- Expressions can use Catalog, Forms and Values. It evaluates a single row,
  including three-valued truth, scalar, date and JSON calls, comparison and
  failures. EvalContext receives subquery results through its callback.
  Expression congruence laws stay accessible to proof users.

The public entry points follow D4.1. The small-concept exception depends on
actual file counts. Executable imports exclude separate law modules. Internal
proofs may use private import all. Public bodies require the D5 justification.
Old paths leave no forwarding files. Lake roots, sorted globs, example imports,
mutant and coverage anchors, and documentation refer to the new locations.

## Verification

- The concept DAG and example import tests reject upward edges and forbidden
  leaf imports. Model ownership, finder isolation, package tests and lake shake
  check the new boundaries. The Nix theoremDependencies graph and compiler import
  closure show zero law modules and no unreferenced source theorems or Prop
  instances in the three executable closures under D4.2.
- The Nix declarationPreservation check compares the move against the PR 2
  inventory using decision 16. The manifest identifies the parent, keeps its
  raw digest, and lists only D6.2 changes with individual explanations. There
  are no law deletions. The status records the output digest for Resolution.
- Public documentation has zero gaps. The text, surface and conformance
  packages and model examples build. The affected mutant cases change their
  verdicts. The full, host Nix and scheduled checks pass. The judge reports
  zero disagreements across all 62 frozen corpora.

## Points that affect the boundaries

In the parent, Shared/Catalog/Checks imported Shared/Resolved/ResolvedExprForm.
Catalog/Checks now uses Forms.Exec. Forms/QueryForm holds the query data
and Forms/QueryTests holds the structural checks. Forms/StatementCounterReads
and Forms/ClockReads inspect expressions without running them.
Expressions/ExprFault defines SubqueryRun and EvalContext. Pulling recursive
query execution into that context would make the layers cyclic.
The BINARY comparison mutants target Collation.key in Expressions/Comparison.
