# ADR 0036 Phase 3a PR 4. Resolution

Created 2026-12-17. DONE 2026-12-18.
[Task and tests](20261217-adr36-phase3a-resolution.task.md).
[ADR](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
[Parent work](20261217-adr36-phase3a-forms-catalog-expressions.status.md).

- 2026-12-17. Located the preparation boundary at
  Schema/Dispatch/ResolveStatement, Shared/Resolved/ResolveState,
  Queries/Preparation/Assignments and Schema/Triggers/TriggerPrograms.
  The only direct importer of Queries/Preparation/ConditionalCreation is
  Schema/Ddl/ConditionalCreation. Its two case proofs use noOpOr_ok.
  The executable name checks do not need that theorem.
  The preservation baseline depends on the final PR 3 revision.
- 2026-12-17. The task review raised no findings. The source import graph
  for resolver definitions reaches query evaluation via QueryRun and
  write operations via RowUpdate. Do not equate that file graph with
  the required definitions. For example, Query.expressions is used in
  preparation, while Query.compoundRun evaluates a compound query.
  Check the declaration references against the PR 3 graph before
  settling the mixed-file boundaries.
- 2026-12-17. SourceKind and the traced_drop and traced_arms registrations
  now belong to Resolution. Scope and Traced import them there.
  RegisterCommand supplies the command and its compile-time registration
  code. The ordinary and meta imports keep the single Lean dependency
  allowed by ADR 0006. Lake shake would otherwise substitute two other
  Lean modules for the meta import. The checks cover the concept graph,
  model roots, ownership, imports and the packages that use traced_arms.
- 2026-12-17. Claude reported no findings on the first Resolution change
  (7589a944 before rebasing). The verified parent is PR 556, 2747304a.
  Its declaration digest is
  `6432b78908ffbf4bda21b0c7fa8aaae131a08e0c98db25e31927d46420ef46d1`.
  Moving TracedAttr changes the generated names of eight registrations
  for traced_drop and traced_arms. Four initializers also encode the
  generated extension name as a Lean.Name argument. The registration
  names, descriptions and initializer expressions agree after substituting
  the module component in those generated names. Decision 16 currently
  covers universe parameters and macro handlers. The owner decision
  about these registration names is pending. No new exception has been
  added and the preservation check remains unchanged.
- 2026-12-17. Split the four CREATE TABLE and CREATE INDEX case and
  simplification proofs into Schema/Ddl/ConditionalCreationLaws.
  Only proof consumers import the case lemmas. The classifier import
  test now guards both conditional creation prefixes, including the
  noOpOr_ok helper. The focused checks cover the model import graph,
  package inventory and the conditional creation conformance and
  public proof cases.
- 2026-12-17. Claude found one test documentation omission in 87aa1ea9.
  The model import test names `run_law_problems` and describes both the direct conditional
  creation import and the indirect query step import in its fixture.
- 2026-12-17. Resolution.Exec now exports scope, name traces, errors
  and restrictions. Resolution no longer imports the upper layers.
  Model imports those modules directly, and KeyCandidates takes its
  catalog types from Catalog.Exec. The consumers of the empty QueryExprs
  wrapper now import OperandProjection. The concept graph test removes
  18 obsolete cycle edges. Checks cover the graph, examples, ownership,
  package roots, the restriction registry and its examples, and Lake shake.
- 2026-12-17. Resolution now owns resolved statements, trigger programs,
  conflict policies, common table and view diagnostics and foreign key
  action names. The trigger and algorithm mutant paths follow the new
  files. The checked documentation of resolved statements uses
  Catalog.writePolicy, so the import stays even though the kernel does
  not need it. Checks cover Lake shake, package roots, examples,
  ownership, the concept graph and restriction registry.
- 2026-12-17. Resolution owns the preparation context, transaction
  state, value issues, literal conversion, catalog changes, scope lookup
  and rename diagnostics. Examples use the public model root. The
  subquery, merged column, join and USING mutant tables follow ScopeNames.
  Checks cover Lake shake, package roots, examples, ownership, the
  concept graph and restriction registry.
- 2026-12-17. Traced, ResolveAll and TracedList now separate trace
  computations from their projection laws. The proofs use import all
  within Resolution. The mixed preparation files that still use
  traced_drop need their own proof splits before the final classifier
  check. Checks cover Lake shake, the graph, examples, ownership and
  package roots.
- 2026-12-17. The owner approved extending decision 16 for generated
  registration names. The [registration task](20261217-adr36-registration-names.task.md)
  covers the exporter and the parent comparison. The previous PR 556
  digest remains the historical value under the earlier exporter.
- 2026-12-17. The [registration comparison](20261217-adr36-registration-names.status.md)
  records the updated parent digest. Use that comparison on both
  revisions. No registration needs a declaration exception.
- 2026-12-17. The move of Syntax.Expr.flexibleNumeric makes its
  matcher's 28 congruence equations private. The previous exporter
  omitted these private generated declarations. Retain the theorems
  whose parent Lean identifies as a matcher and whose suffix is a
  reserved congruence equation name. The compiled fixture in
  tests/test_generated_fingerprints.py checks that only visibility
  changes. Each hidden equation still needs a newlyHidden entry
  and a matching full fingerprint.
- 2026-12-17. Moved function lookup, call forms, CTE scope, collations,
  name records, diagnostic text, view checks, pragma queries, literal
  defaults and trigger RAISE recognition. The ordinal examples privately
  import Init.Data.Repr to compute decimal digits. The columnNumber
  equality remains a checked Lean term in the API and its computation
  is checked in CompoundResolutionExamples, where the numeric literal
  implementation is visible. Neither operation needs a new exposure.
  Removed three obsolete cycle edges. Checks cover Lake shake, package
  roots, examples, ownership, the graph, restriction registries, native
  function names and arities, and column defaults.
- 2026-12-17. Split projection laws from operands, writes, sources
  and query bodies. Forms owns the reflexivity law of its structural
  comparison. Resolution owns the name and expression computations
  that select columns, resolve joins and writes and expand compound
  queries and CTEs. The checked writtenName example joins columnNumber
  in CompoundResolutionExamples. The classifier import test guards all
  Resolution modules. The SELECT source map links to the relocated
  query terms and traced query body. Checks cover compiler headers, Lake shake,
  the concept graph, package roots, examples, ownership, registries,
  grouping, group values and queries.
- 2026-12-17. Extracted query, upsert and statement expression
  traversal from the evaluator. Preparation now reads counter references
  without importing row execution. Resolution also owns subquery, SELECT,
  two-state, view and common table write preparation, with their proof
  files separate. Surface clients use the model root. Conformance uses
  Resolution.Exec until Model.Exec exists, following the Catalog.Exec
  precedent. Tests include model_run_imports_test, test_model_package,
  test_concept_dag, test_model_examples and test_model_ownership.
- 2026-12-17. Resolution.Ddl and Resolution.Write own catalog changes,
  pragma queries, conditional creation, write preparation, trigger
  programs and foreign key checks during preparation. Catalog owns the
  catalog drop laws. The import guard drops its ViewTableInfo exception
  and checks the conditional creation laws under Resolution. Checks
  cover compiler imports of Classify and Resolution.Exec, Lake shake,
  the concept graph, package roots, examples and changed mutant anchors.
- 2026-12-17. Seven sets of SELECT equations now live in
  Resolution.Select. Their proofs use the local resolver bodies.
  The examples import the model root. OperandArmsMoreLaws imports
  the simp command module for its compile-time dependencies. A direct
  import of the Std tree implementation that Lake shake suggested
  would violate the model package boundary. Checks cover Lake shake,
  the compiler import graph, package roots and examples.
- 2026-12-17. Resolution owns the catalog and name trace laws for
  writes with subqueries and common tables, the SELECT result shape
  law, and the effects of transaction control on resolution state.
  Updated the resolver inventory and explained why the operand laws
  preserve the original case split.
  Proof clients can use ResolveState.after and ResolveState.Valid
  without importing execution. Checks cover Lake shake, compiler
  imports, package roots, examples and the concept graph.
- 2026-12-17. Catalog owns nine lookup proof modules that use its
  position search and column lookup definitions. Schema proofs now
  import the column reference rule directly. The new
  Identifier.sameName_eq law in Values lets column lookup use the
  equality of folded names without exposing the implementation of
  Identifier.sameName (D5). Checks cover Lake shake, compiler imports,
  the concept graph, package roots and ownership.
- 2026-12-17. Resolution identifies transaction control and INSERT
  from SELECT. The SELECT, CREATE VIEW, common table write and
  last-element update proofs use the local definitions. The Lake
  roots drop Queries.Preparation.ResolveStatementSingle. Checks
  cover compiler imports, proof declarations in the executable
  closure, Lake shake, package roots and examples.
- 2026-12-17. Forms owns expression traversal and column read bounds.
  Catalog owns the column position bound. Resolution proves the bounds
  for names and scopes, the identity of syntax reindexing and the
  absence of unexpanded views in resolved sources. Checks cover
  compiler imports, Lake shake, package roots and ownership.
- 2026-12-17. StatementAttr and the two sets of statement equations
  now belong to Resolution. The statement dispatch proofs can use the
  resolver bodies without exporting them. The schema proofs import
  these equations by name. Checks cover the generated registration
  comparison, compiler imports, Lake shake and the package tests.
- 2026-12-17. Moved the bounds proofs for calls, operands, keys,
  CHECK expressions, index predicates and table checks into Resolution,
  with the read-default and read-only pragma laws. The proofs inspect
  one expression constructor at a time. Forms characterizes argument
  traversal, column positions and setting pragmas. Catalog characterizes
  the order of column and table checks. Updated the ADR 0036 Lean
  import inventory to include both proofs that need the simp command
  module at compile time. Checks cover compiler imports,
  the concept graph, ownership, example imports, restriction registries,
  package roots and Lake shake.
- 2026-12-17. Read-only classification and result column names now
  live in Resolution.Scope. They need no script execution definitions.
  The surface imports the public model for both. Checks cover the
  query and table-output guide examples, the import graph, Lake shake,
  model roots, ownership and example boundaries.
- 2026-12-17. Separated Query.simple from the rules that evaluate it.
  Resolution now proves the simple SELECT, one-table and no-source
  cases and how column names, predicates and subquery operands resolve.
  Forms characterizes a first table source and Values characterizes
  decimal literal one. Two more proofs use the command module allowed
  by ADR 0006 for compile-time simp dependencies. Checks cover the
  concept graph, classifier imports, Lake shake, package ownership,
  public examples and resolution of simple statements.
- 2026-12-17. Moved the single-subquery SELECT proofs and the
  correlated scope and outer source laws into Resolution.Select.
  The statements using those proofs still have their execution
  claims in Schema.Dispatch. Checks cover compiler imports, Lake
  shake, ownership, package roots and query examples.
- 2026-12-17. Moved table-valued pragma resolution and assignment
  bounds to Resolution. The comparison of a BINARY value with text
  belongs to Expressions, and the identifier prefix law to Values.
  Characterizing laws for literal reads, column lookup, default
  affinity and identifier folding keep the computations private.
  The two table-info proofs use the allowed simp command module.
  Checks cover Lake shake, compiler imports, ownership, the package
  graph, examples and pragma resolution.
- 2026-12-17. Resolution builds count and aggregate queries and proves
  the shape of the result, including scalar subqueries. The execution
  properties remain with the query engine. Forms characterizes the
  failure flag of aggregate outputs and the absence of a deciding row
  for COUNT. The count and scalar shape laws import the allowed command
  module. ADR 0036 now points to the importer list in ADR 0006.
  The proof facade exports both attribute modules so the trace
  registrations stay visible to proof clients. Checks cover Lake shake,
  compiler imports, package and example
  boundaries, column output and aggregate queries.
- 2026-12-17. Resolution constructs the repeated-key query and proves
  its grouping and resolution laws. Evaluation stays in Queries.
  Forms exposes the fallible-call test on a step through a law.
  Checks cover Lake shake, compiler imports, package and example
  boundaries, grouping terms and duplicate-key queries.

## Preservation against PR 556

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3a-resolution-preservation.json) records the
14,753 declarations of 2747304a under the revised exporter described in
the [registration record](20261217-adr36-registration-names.status.md).
Nix produced 14,768 rows in
`/nix/store/j0dp8lcmwqmb3i2mm9hb4ikvk143gk0d-belay-declaration-fingerprints`.
The check passed in
`/nix/store/nxa8qa47i2ia5d9dhm5kn67agb7d9vh5-belay-declaration-preservation`.
No declaration was removed. The 28 generated congruence equations for
Syntax.Expr.flexibleNumeric changed only in visibility.

The 15 new theorems let clients reason about lower concepts without
unfolding their implementations. Identifier comparison and construction
account for sameName_eq and sameName_ofString. Catalog checks use
affinity_undeclared, allChecks_eq and columnPosition_cons. Traversal
uses any_cons, any_nil, isColumnFrom_step, isFallibleCall_step and
readsBelow_literal. Aggregate shape uses minOrMax_countRows and
canFail_aggregate. Source lookup uses first_eq, pragma reads use
readsOnly_setting_some and the literal SELECT proof uses numericValue_one.

## Executable imports and documentation

The Nix [dependency exporter](../tools/theorem_dependency_exporter.lean)
loaded all 1,720 selected modules. The report is in
`/nix/store/4hg8cp2r67vwgd6df0bw9bn2538j9gf7-belay-theorem-dependencies`.
Compiler headers give 313 model modules reachable from Resolution.Exec
through private or public imports. Of these, 190 belong to Resolution.
None is a separate law module. Following type and body references from
source definitions, abbreviations and non-proof instances reaches all
14 source theorems and all three proof instances in the closure. The
Resolution modules themselves introduce none of these proofs.

The Nix documentation inventory in
`/nix/store/fsc97knz9ijrk61jcrpq9hd6pfwbs32q-belay-public-documentation-1`
checked all 7,280 authored public declarations with no gaps.

## Review corrections

- 2026-12-17. Addressed the four documentation findings from review
  20261217T222327Z-67576ee5. The call, name and table bounds comments
  now point to OperandBoundsLaws. The statement of Expr.isColumnFrom_step
  covers every width and both column and non-column nodes. Checks cover
  the old module names, the package boundary and the Verso comments.
- 2026-12-17. Addressed review 20261217T225216Z-24d20d8e. The
  statement of QuerySource.first_eq now names the constructor and
  specifies which table position it reads. The module check includes
  its Verso reference.
- 2026-12-17. Addressed review 20261217T225626Z-a9634e08. The BINARY
  comparison law states the quantifiers and the consequence for NULL
  and numbers. Checks cover the documentation in ComparisonLaws.
- 2026-12-17. Addressed review 20261217T231428Z-4b5c5258. The
  duplicate-key query documentation describes the grouping and the
  supplied result expression. Its module check covers the examples
  of projecting a constant or the group key in the comment.
- 2026-12-18. The integration test for column default preparation
  compiled a Lean snippet that still imported Schema.Columns.AddColumn.
  It now uses the public model root. The test compares constantDefault
  and resolveAddColumn with native preparation on SQLite 3.51.0 and
  3.46.0. Its cases and expected outcomes are unchanged.
- 2026-12-18. ReplayResolvedExpr now imports the public model root.
  The surface layer test found that replay imported SingleWriteLaws
  directly after the split. Checks cover tests/surface_layers_test.py
  and compilation of the counterexample printer and its consumers.
- 2026-12-18. Updated the witness for source_uncertainty_ignored in
  tests/conformance_query_source_mutants_test.py. ADR 0035 already
  models source-limit-second-column-uncertain. Joining on that second
  column makes the existence of an output row depend on the LIMIT
  choice. The test records the join separately so the frozen corpus
  and the mutation stay intact. Checks cover the named mutant,
  tests/mutant_guards_test.py and tests/mutation_edits_test.py.
- 2026-12-18. Addressed review 20261218T022908Z-7ba81feb. The mutant
  table owns the additional join case and refers to its name directly.
  The source corpus documentation now distinguishes both LIMIT cases
  from the two cases still outside the model. Checks cover the named
  mutant, guard and edit tests and tests/test_mutant_suite_inputs.py.

## Verification on 2026-12-18

The full Nix test reports contain 1,609 tests across 26 suites, with
no failures, errors or skips, in
`/nix/store/4sr71pwnma67kq4zf4284djqilr6x7kv-belay-test-reports`.
The host Nix suite passed 103 tests. The judge reported 5,824
agreements, 2,102 unsupported cases and zero disagreements across
62 frozen corpora in
`/nix/store/4n7qb16sabb51pjqihycddbs3s5hzfha-belay-verdict`.

The selected mutation tests use the Nix conformance runtime. Of
77 tests, 76 passed on the first run. The remaining test passed
with the join witness described above, including the rerun after
moving the witness to the mutant table.

All 56 scheduled checks passed in
`/nix/store/nx9svhlkjx1d0hifyjb649fkc4jhgb6h-belay-scheduled-check-reports`.
