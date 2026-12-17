# ADR 0036 Phase 3a PR 3. Forms, Catalog and Expressions

Created 2026-12-17. DONE.
[Task](20261217-adr36-phase3a-forms-catalog-expressions.task.md).
[ADR](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
[Previous change](20261211-adr36-phase3a-certificates-values.status.md).

- 2026-12-17. Located the syntax, constraint and evaluation boundaries in
  Shared/Syntax, Shared/Resolved, Shared/Catalog, Shared/Execution and
  Queries/Evaluation. ExprEval defines evaluate, eval, mayFailOn and mustFailOn.
  Check the import graph, compiled dependencies and declaration fingerprints
  against the final PR 2 revision. The test suite is in the task file.
- 2026-12-17. Made the task state explicit after review of 8df0564d.
- 2026-12-17. Forms now owns the unresolved syntax and resolved query
  data, pragma forms, rewrite edits, and structural predicates for clock and
  counter reads. Forms.Exec exports the executable files. SyntaxEquality
  supplies the proof used by the decidable equality instance. The clock
  predicate uses Values.Exec directly. The counter predicate imports ExprAny
  for its checked documentation. The preservation manifest uses the PR 2
  parent 47917ee9 and decision 16. Tests cover the concept graph, example
  imports, package roots and declaration preservation.
  The package and ownership tests now ignore trailing Lake shake comments
  in import headers. The two import fixtures cover this case. The import
  audit uses lake shake --keep-implied to keep direct dependencies on
  Values.Exec that are also available through other form definitions.
- 2026-12-17. Addressed the four documentation findings on ca9a89ed.
  The source maps point at the moved definitions and tests. The Forms
  entry point and the predicate files now explain when to use them.
- 2026-12-17. Catalog now owns the schema, database, parent key lookup,
  declared types, admission predicates, NOT NULL and strict column checks.
  The lookup and admission proofs live in three separate law modules.
  Table.KeysUnique needs LiteralData.keyEqual to evaluate index expressions
  and filters. It stays with the CHECK predicate in Schema.Rows.
  ADD COLUMN clients import Schema.Columns.Database directly. The native
  column adapter uses Catalog.Exec, following the Bags.Exec precedent until
  Model.Exec exists. Importing the proof root there would bring all three
  law modules into Classify. Use the compiler header audit and lake shake
  --keep-implied to check these dependencies.
  The Forms docstring now distinguishes readsRunValue from the one-node
  predicates, addressing the follow-up review of 670dfe81.
- 2026-12-17. Expressions separates single-row evaluation from its proofs.
  SubqueryRun and EvalContext remain with ExprFault. The caller supplies
  subquery results. The TransCmp instance for Collation.compare is used
  only in proofs and now lives in ComparisonOrderLaws. Four mixed
  Queries.Evaluation entries leave the conformance import exception list.
  Mutant paths now refer to Expressions. The tests include the concept
  graph, model examples, ownership, package inventory and run imports.

### D5 and D6.2 decisions for Expressions

The manifest adds four theorems. None changes a computation.

- Value.compare_eq_text lets the collation proof use BINARY equality
  without unfolding the rank and byte projections. Value.compare_null
  moves to the same Values law file and keeps its name and statement.
- ScalarFunction.canFail_iff identifies the six cases the safety proof
  excludes without exposing the implementation of canFail.
- Expr.any_step gives the immediate children inspected by a traversal.
  The congruence proof uses it for the expression induction cases.
- Arguments.any_step gives the corresponding equation for a list of
  arguments. Congruence uses it in the nonempty list case.

Value.isNull has the one new exposure. The existing checked Verso example
for Value.truth computes the truth of integer 2 by definitional equality.
A theorem about isNull cannot make that reduction happen. Truth imports
ExprFault privately with import all for the same example.
- 2026-12-17. Corrected the expression and context proof links in the
  SELECT source map and proof agreement record and both ExprFault
  references in ADR 0035 after review of 34fc6417.
- 2026-12-17. Addressed the four documentation findings on 4668c804.
  The preservation record separates the column checks from CHECK and
  uniqueness. ADR 0014 points at Catalog/Keys. ADR 0022 distinguishes
  the original admission invariant from the current Database.Valid.
  ParentKeys documents table lookup and points to ParentKeyLookup.
- 2026-12-17. Chose Catalog/ReportedTypes to avoid using a retired
  type name as part of a module name. The existing ADR 0008 source
  check covers imports as well as definitions. The type reporting
  functions and their Lean names are unchanged.

### Nix preservation and dependency evidence, 2026-12-17

The PR 2 parent has 14,749 declarations. All remain unchanged. The four
theorems listed above bring the inventory to 14,753. No visibility change,
transfer or deletion was needed. The digest for the Resolution comparison is
`6432b78908ffbf4bda21b0c7fa8aaae131a08e0c98db25e31927d46420ef46d1`.

| Nix check | Result path |
| --- | --- |
| Preservation | `/nix/store/rsfld3v15jg0rbn4q2iw6drjblw9w72r-belay-declaration-preservation` |
| Fingerprints | `/nix/store/4jw3b2lcvspzagx9jyd469k9kbx0dbjv-belay-declaration-fingerprints` |
| Documentation, 7,265 of 7,265 | `/nix/store/8mgbxnhz7p1xvgw7f1zvsmb2irq3jyl6-belay-public-documentation-1` |
| Dependencies, 1,683 of 1,683 modules | `/nix/store/yqwj3mcyjnbgkk8mma5cv7ma27ra2fh8-belay-theorem-dependencies` |

For each entry point the compiler headers include both private and public
imports. The Nix graph includes type and body references. Starting from the
source definitions, abbreviations and non-proof instances and following
those references reaches all 14 source theorems and all 3 proof instances
in each closure. None contains a separate law module.

| Entry point | Modules | Starting declarations | Unreached proofs |
| --- | ---: | ---: | ---: |
| Forms.Exec | 97 | 591 | 0 |
| Catalog.Exec | 115 | 679 | 0 |
| Expressions.Exec | 123 | 721 | 0 |

### Completion on 2026-12-17

The full Nix test reports contain 1,603 tests across 26 suites, with no
failures, errors or skips, in
`/nix/store/wjzd1j7dlqw8084arvqhz59vkv8kff69-belay-test-reports`.
The host Nix suite passed 103 tests. All 56 scheduled checks passed in
`/nix/store/m7n8ismzbhf5zbmr9ihw84fgj8hxr9qr-belay-scheduled-check-reports`.
The judge reported 5,824 agreements, 2,102 unsupported cases and zero
disagreements across 62 corpora in
`/nix/store/sih777b29daibslkvfxv9y6nq5n0b7ad-belay-verdict`.

The selected mutation tests cover coalesce, date inputs, subqueries,
expression forms, collation, strict types, dropping objects, type affinity,
the three comparison mutations and text functions. The final selection
uses the Nix conformance runtime for the renamed module.
