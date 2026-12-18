# ADR 0036 Phase 3a PR 4. Resolution

Created 2026-12-17. DONE 2026-12-18.

[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.1, D3.3, D4 through D6 and decision 16 apply.

## Observable behavior

Resolution prepares a statement against a catalog without importing query
execution, writes or script execution. Its executable entry point exposes
the resolved statement, scope, context, state, errors and resolvers for
queries, DDL, DML, pragmas and trigger bodies. It can use Expressions,
Catalog, Forms and Values. Resolution keeps the existing Lean names,
types, computations and axioms. The public proof entry point supplies
the resolution laws and statement dispatch equations.

SQL programs retain their name traces, constant folding, preparation
errors, and effects on the catalog during preparation. In particular,
CREATE TABLE and CREATE INDEX with IF NOT EXISTS still check names in
SQLite order and stop at the same point when creation is a no-op.
Their case proofs remain available without putting noOpOr_ok in
the executable import closure.

## Verification

- The compiler import graph and theoremDependencies establish D4.2
  for Resolution.Exec. No separate law module enters that graph.
  Each retained source theorem and proof instance is reachable from
  executable declarations. The model run and finder checks guard the
  classifier and finder boundaries.
- Concept graph, ownership, example import and package tests cover the
  new locations. The public documentation check has zero gaps. The
  model, text, conformance, surface and example packages compile.
  Lake shake checks the imports.
- The preservation manifest compares the declarations against the
  completed Phase 3a PR 3 digest. Every D6.2 exception has a reason in
  the status file. No law is deleted.
- The full, host Nix and scheduled checks pass. The judge reports no
  disagreements across the 62 frozen corpora. Each affected mutant
  test, selected by name, still changes a verdict.

## Constraints on the split

Schema/Ddl/ConditionalCreation combines the executable name checks
with proofs that import Queries/Preparation/ConditionalCreation.
The two files have the same basename. StatementArms, TracedAttr and
StatementAttr also require attention to the visibility of attributes
and generated declarations. Resolution/QueryExprs already occupies the
target directory. Phase 3b owns consolidation. Only concept and proof
boundaries warrant splitting files here. Mutant and coverage anchors,
Lake globs and current documentation must follow the moved declarations.
