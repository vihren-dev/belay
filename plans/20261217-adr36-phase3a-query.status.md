# ADR 0036 Phase 3a PR 5. Query

Created 2026-12-17. DONE 2026-12-18.
[Task and tests](20261217-adr36-phase3a-query.task.md).
[ADR](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
[Resolution](20261217-adr36-phase3a-resolution.status.md).

- 2026-12-17. Located the evaluation roots in Queries/Evaluation/QueryResults,
  Queries/Steps/BlockRelation and Schema/Dispatch/NestedDispatch. The
  read-only pragmas start in Schema/Rows/IntegrityCheck and ForeignKeyCheck.
  Schema/Dispatch/QueryReadiness imports Shared/Execution/Execution for the
  error type. Model/Finders imports the decoders and searchers directly.
  The preservation baseline depends on the final Resolution revision.
- 2026-12-17. The task review raised no findings. Query.Exec supplies the
  list evaluator, compound choices, block certificates and summation.
  Query also exports the integer overflow laws and groupRow_none.
  The classifier no longer needs the exemption for GroupRow.
  Values owns fitsInt64Range_iff and the new fitsInt64Range_zero,
  which establishes the initial sum without unfolding the range check.
  OperatorChoice and CompoundChoices are dependent types. The index
  compoundOperators must also reduce across modules. Otherwise Lean
  infers different compilation types for CompoundChoices.foldl in
  the defining module and its clients, even with a private import all.
  An equality theorem cannot change the inferred compilation type.
  Six imports in Bags supply names for Verso references. The keep
  comments tell Lake shake why those imports are necessary.
  Checks cover Lake shake, compiler imports, the GroupRowLaws guard,
  package roots, examples, ownership, finder isolation and the anchors
  for aggregate, compound, DISTINCT, numeric, query and WITHOUT ROWID
  mutants.
- 2026-12-17. Split binding of LIMIT and OFFSET from the laws about a
  successful binding and a window without parameters. The proof clients
  import QueryWindowLaws directly. The classifier exemption now covers
  only Schema.Dispatch.Subqueries. The checked Verso assertions about
  text and NULL live in QueryWindowExamples beside the kernel examples,
  since numericStore stays private to Values. Checks cover the compiler
  imports, QueryWindowExamples, Lake shake, the query boundary, ownership,
  package roots and parameter mutant anchors.
  Query.Eval also owns the join and compound evaluators, failure and
  certainty checks, and subquery window checks. The dispatcher imports
  SettledRun directly. Checks also cover joins, compound execution,
  subqueries and the affected mutant tables.
- 2026-12-17. Query.Calm evaluates integrity and foreign-key pragmas.
  RowChecks and ParentLookup supply the read-only predicates used by
  those pragmas and writes. The write operations remain in Schema.
  The laws for empty table blocks and failure messages stay outside
  Query.Exec. KeyExamples checks the Verso example for identical text.
  Checks cover Lake shake, compiler imports, package and example
  boundaries, ownership, keys, checks, indexes and affected mutants.
  DatabaseSources and SubqueryContext supply the runs of nested queries
  over a database. SubqueryContextLaws owns statementContext_nil. The
  classifier test now uses an empty exemption set. Its replacement by
  the compiled check remains part of PR 8.
- 2026-12-17. Query.Eval now links and runs nested queries. Query.Steps
  checks certificates and lists expression bodies. Query.Calm supplies
  readiness, ranking, JSON and statement clock checks. ExecutionError
  lives with the query checks that report it. Outcome stays in Shared.
  ExpressionReader.Pick and Occurrences.Cert expose their types to
  dependent clients. The decision procedure for ExpressionBody.Checked
  keeps its implementation private. Checks cover compiler imports, Lake
  shake, source ownership, finder isolation, model and example imports,
  and mutant anchors for nested expressions, clocks and JSON.
  ExpressionEntry alone uses backward.proofsInPublic. Lean otherwise
  extracts the bounds proofs for the two indexed fields into an extra
  auxiliary theorem, changing the constructor and ten related fingerprints.
- 2026-12-17. Query.Eval now owns the laws for grouping, aggregates,
  block certificates, scans and possible results. Catalog supplies
  Table.filterRows_rows. Bags supplies slice_none, slice_some and
  Ranked.map_groups. These lemmas let clients reason about filtering,
  windows and maps without seeing how the lower concepts implement them.
  Checks cover Lake shake, compiler imports, package and example imports,
  finder isolation, model ownership and the affected mutant anchors.
- 2026-12-17. Query.Steps states what rows and aggregate choices a
  query block permits. The grouping and extremum proofs import the
  Bags laws separately from the executable interface. Checks cover
  Lake shake, compiler imports, package and example imports, finder
  isolation, ownership and affected mutant anchors.
- 2026-12-17. Query.Eval contains the running sum, overflow, order and
  EXCEPT laws. Expressions owns integer collation comparison. Values
  supplies Value.compare_integer and fitsInt64Range_of_bounds so the
  proofs can use the order of integers and the signed 64-bit endpoints
  without unfolding the value representation. ADR 0035 now identifies
  the block certificate and relation modules in Query.Eval and Query.Steps
  (review 20261218T001456Z-708bb35d). Checks cover Lake shake,
  compiler imports, package and example imports, ownership, finder
  isolation and the affected mutant anchors.
- 2026-12-17. RankedRun and BlockCheck supply the ranked evaluator and
  certificate checker in Query.Exec. Query.Steps proves the block laws
  separately. Bags owns the zero-limit laws for rankings and lists.
  Its new equations describe canonical empty rankings, aggregate
  choices, first occurrences, DISTINCT, rank lists and arrangements.
  Values.Json proves that skipping NULL labels preserves JSON objects.
  ADR 0035 now names the checker and law files separately (review
  20261218T001651Z-5e2a31bc). The group and choice examples qualify
  Resolved.Output. The block finder example imports the model root
  for the proof that a successful search yields a valid certificate.
  Checks cover Lake shake, compiler imports, package and example
  boundaries, ownership, finder isolation and affected mutant anchors.
- 2026-12-17. Query.Steps gives the bag semantics of joins, derived
  sources and compound queries. The proofs use the public Bags laws
  for traversal, filtering, ranking and DISTINCT. ADR 0035 now distinguishes
  the check over source rows from the Level 1 check over a database
  (review 20261218T001854Z-aa465957). Checks cover Lake
  shake, compiler imports, ownership, finder isolation, package roots,
  examples and mutant anchors.
- 2026-12-17. Query.Steps relates nested runs to the rankings of
  subqueries. The block and compound proofs give soundness and
  completeness for the nested choices. Bags characterizes arrangements
  with arrange_iff. Forms describes the nodes that name subqueries.
  Resolution gives the order of the expressions of a query. Checks
  cover compiler imports, package and example imports, ownership,
  finder isolation, Lake shake and the affected mutant anchors.
- 2026-12-17. Query.Calm relates readiness to the errors of query
  runs. The law for applying the run to a database stays in statement
  dispatch. Query.Steps proves which reads suffice for a group, block
  or nested source. Expressions proves agreement on a row and Bags
  proves that mapping and filtering depend only on members. Checks cover compiler
  imports, ownership, finder isolation, package roots, examples,
  Lake shake and the affected mutant anchors.
- 2026-12-17. The executable expression-table check now lives in
  Query.Steps. Its proofs show that the table supplies permitted
  expression reads and that a successful check certifies a ranking.
  Query.Finders supplies proposals only through the separate Finders
  entry point. The examples import that entry point. Checks cover
  compiler imports, finder isolation, the public example imports,
  the concept graph, package roots and affected mutant anchors.
  Expressions characterizes empty contexts and certain reads.
  The permitted_reads proof has a local heartbeat limit for checking
  the dependent picks and certificates of table entries.
- 2026-12-17. Moved the proofs about operand rankings, compound
  endings, nested checks, concatenation and finite read sets to
  Query.Steps. Query.Calm proves that reordering input rows preserves
  readiness. The proofs use the public singleton ranking and window
  laws from Bags and the faultless join law from Expressions. Checks
  cover compiler imports, example and finder boundaries, ownership,
  Lake shake, package roots and affected mutant anchors.
- 2026-12-17. Query.Calm proves when a query has no expression faults
  or SUM overflow. Query.Eval covers joins, compound runs and the
  results allowed by a window. The expression-only premises belong
  to Expressions. Resolution gives the lists of expressions checked
  for a query. Bags describes the ranking of unordered projected
  rows. Checks cover compiler imports, finder isolation, package roots,
  ownership, query examples, Lake shake and affected mutant anchors.
- 2026-12-17. Query.Steps relates readiness to the endings of
  nested blocks and compound queries. It also proves that expressions
  with no subquery readers admit the required certificates. Expressions
  describes quiet and certain lookups and when replacing the lookup
  preserves a node's reads. Forms identifies json_each sources.
  Addressed review 20261218T024016Z-2086382e by linking QuietAt to
  PlainExprLaws in ADR 0035. Resolution shows why binding a limit
  and offset leaves the query’s
  expressions unchanged. Checks cover compiler imports, finder isolation,
  ownership, examples, package roots, Lake shake and mutant anchors.
- 2026-12-17. Query.Steps relates listings to the permitted rankings
  and constructs a valid certificate for each ranking under the
  success premises. Query.Eval describes the outer cells available to
  correlated subqueries. Bags gives the first step of canonicalization
  for a list of rows. The proofs about table indices use explicit bounds
  from the dependent entries. Checks cover Lake shake, compiler
  imports, ownership, examples, finder isolation and mutant anchors.
  Reviews of 50267645 and 65363b89 led to corrections to the statements
  about zero, foreign-key lookup and scanning, and the empty set of
  classifier exemptions. PR 8 removes that set with the compiled check.
- 2026-12-18. Five ExpressionRoot theorem statements keep their
  indexed reads' bounds proofs inline with scoped backward.proofsInPublic.
  Otherwise Lean extracts those proofs and changes the theorem types.
  Checks include comparing the declaration fingerprints.
- 2026-12-18. Query.Steps owns the default records for a block and
  the certainty check over its groups, DISTINCT choices and window.
  Query.Eval and Query.Steps use the Bags slice laws to count rows
  after applying the offset and limit. Checks cover compiler imports,
  Lake shake, ownership, finder isolation, examples, declaration
  fingerprints and mutant anchors.
- 2026-12-18. Query.Eval and Query.Steps supply the projection,
  aggregate and DISTINCT rules. Query.Calm describes calm and quiet
  statements. Expressions owns parameter binding and query faults.
  Resolution states which expressions a query statement reads. Bags
  owns the membership law for first occurrences and the law for a
  single arranged row. The Queries.Steps facade is gone.
  Review 20261218T032959Z-754c9084 corrected the expression congruence
  fixture import and the owner names in the observation record. The
  checks include compiling ClaimsExpressionCongruence.
  The import tests now exercise Query.Steps. Checks cover the compiler graph,
  finder isolation, Lake shake, ownership, examples, declaration
  fingerprints and mutant anchors.
- 2026-12-18. Values proves when JSON operations, LIKE, GLOB and
  printf produce SQL values. Expressions uses these results to prove
  that calls with valid arguments succeed. The original jsonSucceeds
  theorem keeps its type. Checks cover FunctionCallSafetyCases,
  compiler imports, Lake shake,
  ownership, finder isolation, examples, declaration fingerprints and
  mutant anchors.
- 2026-12-18. Expressions owns SQL comparisons and the truth rules
  for IN, including the comparison of an integer probe. Resolution
  supplies comparison affinity laws, also used in the documentation
  of the rowid alias query law. Values describes the ordering
  of integer and text values and whether storage preserves NULL.
  Forms relates readsBelow to the search for an out-of-range column.
  Checks include ClaimsExpressionCongruence and RowFilterCases.
  Checks cover compiler imports, Lake shake, ownership, finder
  isolation, examples, declaration fingerprints and mutant anchors.
- 2026-12-18. Query.Eval now owns the DISTINCT, compound membership,
  existence, join and bounded SUM rules. Expressions proves how a
  direct NOT BETWEEN comparison constrains a value. Values supplies
  the two ordering laws for comparing text and blobs to integers.
  Checks cover compiler imports, Lake shake, ownership, finder
  isolation, examples, declaration fingerprints and mutant anchors.
- 2026-12-18. Query.Eval counts rows that satisfy a condition and
  relates the count to table storage order. Resolution lists the
  expressions of a count query. Expressions interprets a count as
  a subquery result and proves the comparison with one. Checks cover
  compiler imports, Lake shake, ownership, finder isolation, examples,
  declaration fingerprints and mutant anchors.
- 2026-12-18. The checks include SourceAgreement.
  Query.Exec lists the possible rankings of a SELECT
  statement. Query.Steps proves that source, occurrence and expression
  readers agree when the databases agree on the relevant lookups.
  Forms explains which joins are excluded when a query reads no
  initial or no current data. Bags owns the list mapping result shared
  by readers and foreign key checks. Checks cover compiler imports,
  Lake shake, ownership, finder isolation, examples, declaration
  fingerprints and mutant anchors.
- 2026-12-18. Query.Calm characterizes expressions and argument lists
  that contain no fallible calls, clock reads or counter calls. Forms
  now describes the clock and counter tests at a single expression node,
  so these proofs use the public laws of the traversal. Checks cover
  compiler imports, Lake shake, ownership, finder isolation, examples,
  declaration fingerprints and mutant anchors.
- 2026-12-18. The checks include RowFilterCases.
  Query.Eval proves that mapping a table's rows preserves
  scan order when rowids and primary-key cells are preserved. Bags owns
  the stable sort and Boolean filter results shared with write proofs.
  Checks cover compiler imports, Lake shake, ownership, finder isolation,
  examples, declaration fingerprints and mutant anchors.
- 2026-12-18. The owner changed the development and review process.
  Lean edits use a persistent language server. The review command
  compares the whole PR with its base after focused checks and before
  full verification. The review tests cover stacked branches, an
  advanced target, file lists and rejection of empty or unreadable diffs.
- 2026-12-18. Query.Exec supplies the possible scan orders and the
  tests for streaming, faults and ordering used by INSERT SELECT.
  Query.Eval proves the permutation and single-order results. The
  insertion itself remains with the write code. Checks cover compiler
  imports, Lake shake, ownership, finder isolation, examples,
  declaration fingerprints and mutant anchors.
- 2026-12-18. The checks include ClaimsExpressionCongruence.
  Expressions owns row-wise evaluation and context
  independence. Query.Calm proves that row-wise expressions are calm
  and that the Boolean calm check suffices. The agreement record now
  points to the separate proofs. Checks cover compiler imports, Lake
  shake, ownership, finder isolation, examples, declaration fingerprints,
  local links in the agreement record and mutant anchors.
  The row-wise calm proof uses the basic calm laws for leaves and
  unfolds one traversal step at compound nodes to preserve its axiom
  set. The comment on Query.expressions_eq now states the equality
  and list order explicitly (review 20261218T010708Z-d6bfba91).
- 2026-12-18. Query relates simple reads before and after a row gains
  columns. It also gives conditions for calm or quiet SELECT statements,
  including pragma and aggregate reads. Resolution characterizes the
  expressions of these queries. Expressions owns comparisons of columns
  with bound parameters, and Values proves that TEXT affinity retains
  text unchanged. Checks cover compiler imports, Lake shake, ownership,
  finder isolation, examples, declaration fingerprints and mutant anchors.
- 2026-12-18. The checks include RowFilterCases.
  Query now gives the laws of correlated probes and
  two-state differences. Resolution describes the expressions in
  projections, including those with outer bindings. Expressions
  relates SQL equality to equality of evaluated operands and gives
  the bound-context facts. Bags proves the general list lookup and
  filtering results. Checks cover compiler imports, Lake shake,
  ownership, finder isolation, examples, declaration fingerprints,
  local links in the agreement record and mutant anchors.
  The Queries guide links to the new module locations, the example
  tree and the two remaining preparation files. The check follows
  each relative link from its containing README.
- 2026-12-18. Query.Exec supplies the sample ranking for a permitted
  result. Query.Steps proves that the sample is sound and explains when
  listing, coverage and readiness rule out a sample. Review
  20261218T012431Z-181f108f prompted more precise descriptions of the
  five read agreement assumptions and the readiness checks. Review
  20261218T032349Z-184beed7 clarified both cases of lookup agreement
  and both results of the json_each source test. Reviews
  20261218T033330Z-cb7e33d7, 20261218T033501Z-39926872 and
  20261218T033618Z-cc5fe1fb led to a shared ValidEscape predicate
  and more precise statements of the JSON, column and integer rules.
  Checks include FunctionCallSafetyCases and
  cover compiler imports, Lake shake, ownership, finder isolation,
  examples, declaration fingerprints and mutant anchors.
- 2026-12-18. Query.Eval describes rows from tables, joins, derived
  queries, pragmas and json_each. It also proves that an unread initial
  or current database can change without affecting the stated results.
  Dispatch keeps the connection and statement rules. Catalog gives
  the width of a row in a table with the width invariant. Expressions
  explains why adding a possible fault cannot turn a nonfatal input
  into a certain failure. Checks cover compiler imports, Lake shake,
  ownership, finder isolation, examples, declaration fingerprints and
  mutant anchors.
- 2026-12-18. Query.Eval now relates the statement context to bound
  parameters and proves how correlated subqueries, IN, EXISTS and
  EXCEPT read joined rows. The connection run rule stays in Dispatch.
  Expressions gives the value projection, the effect of replacing
  subquery runs, the fields of plain and bound contexts, and the
  negation and fault laws these proofs use. Callers now import the
  connection, SELECT run rule and write operations they previously
  reached through the query proofs. Checks cover compiler
  imports, ownership, finder isolation, examples, Lake shake,
  declaration fingerprints and mutant anchors.
- 2026-12-18. The catalog computations for a table read and the
  single-statement SELECT proofs now live in Resolution.Select.
  The one-table query constructor is shared by the resolver and
  the query proofs. Its equation lets the latter reason about
  the outer row without unfolding resolution internals. The two
  surface clients of Statement.asQuery? import Resolution. Checks
  cover imports, Lake shake, ownership, examples, affected mutant
  anchors and declaration fingerprints, including the axiom set of
  Syntax.Statement.select_of_asQuery. The SELECT source map separates
  the links to proofs that moved to different modules. Checks cover
  link targets and the declarations listed at each location.

## Preservation and executable imports on 2026-12-18

The Nix declaration comparison with Resolution at 16a0073a preserved
all 14,768 parent rows unchanged. The 76 additions are theorems,
74 exported and two private. No declaration changed visibility or
moved to examples. The candidate has 14,844 rows with SHA-256 digest
`34a0ef65c5e007c7c7b25b0a9128e3d88ac889843b88ce997992b5a3e4c5e826`.
The inventory and verification result are in
`/nix/store/m3vrhyr92cl7s8yhl7gdh2jqy5mq8blm-belay-declaration-fingerprints`
and `/nix/store/dv2srq2qk34hid3kjklj7jibajizg1mg-belay-declaration-preservation`.

The Nix dependency report in
`/nix/store/mffg95yjrcrcdq33b7gh9z1yyk5ylvq4-belay-theorem-dependencies`
loaded all 1,745 selected modules. Compiler headers give 402 model
modules in the import closure of Query.Exec, including 61 in Query.
No separate law module occurs there. Following type and body references
from 1,929 source definitions, abbreviations and non-proof instances
reaches all 37 source proofs. These include six private proofs and
three proof instances. Another 19 theorem records with source positions
are compiler projections of structure fields.

## Public documentation

The Nix inventory in
`/nix/store/gb9sbmmynsmw6r9bwbw02h42xp7cx06r-belay-public-documentation-1`
checked all 7,354 authored public declarations. Every one of the
7,280 public names documented in Resolution remains present. The
74 additions have checked documentation. The two helper theorems
column_probe and comparison_plain in Query.Eval.InColumnLaws are
private and enter the declaration comparison only.

## Why the Query proofs need new laws

The [preservation manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3a-query-preservation.json)
names the added declarations. Each is a theorem. The public laws let
a client use a fact without importing the implementation of a lower
concept. They cover these proof obligations.

- Bags connects aggregate choices, arrangements, DISTINCT and ranked
  groups to their list descriptions. The window and slice laws handle
  unordered results, singletons and an absent or present bound.
- Values supplies the comparison and rank facts for integer, text and
  blob operands, the 64-bit bounds, and the behavior of text storage,
  LIKE, printf and JSON calls used in expression checks.
- Forms identifies source terms, the absence of a current or initial
  source and the json_each case. The expression traversal rules locate
  subqueries and reads of columns, clocks and counters.
- Catalog supplies the width of a row in a table whose rows have the
  declared width, and describes the rows left by filtering a table.
- Expressions gives the result and fault of evaluation, including
  negation, equality, literal operands, and joins of faults. The
  context laws relate quiet and certain runs to individual lookups.
  The congruence laws justify replacing subquery answers when the
  expression reads the same values.
- Resolution describes which expressions a query or statement reads.
  The cases include scalar and aggregate projections, first and initial
  sources, window bounds, a one-table query and the table_info pragma.
- The private IN proofs use comparison_plain to rule out a fallible
  call in a comparison of columns and column_probe to recover a
  column or NULL without a fault.
- Count review. The observation record links the subquery result and
  matching-row count to their separate owners. The Query.Eval module
  explains its use of scan rows. Checks cover the source links and
  the model build.
- Agreement review. The SELECT source map labels PossibleResults
  and PossibleOn by their current module names. The proof record
  names SourceAgreementLaws. Checks cover both source links.
- BlockCertificateLaws imports the Bags executable facade for tie
  groups and the separate proof module for their laws (D4). Checks
  cover imports, compilation and Lake shake.
- The clock and counter laws now list every expression constructor
  explicitly, following review of the calm expression proofs. The
  counter documentation states both directions of the test. Checks
  include the Query build, Lake shake and declaration preservation.
- PR review against Resolution. The new subquery and source laws list
  every constructor. Removed three empty directories' redirect files
  and the obsolete Queries.Evaluation import guard. Updated the source
  map, ExecutionError location and review errors. Checks cover the
  model build, model run imports, review ranges and source map links.
- Nix model suite. The stateful error-seeking test could not compile
  its isolated models because they lacked the row checks moved out of
  LiteralData. Each model now copies Query.Calm.RowChecks before the
  write definitions that call it. The test still requires every seeded
  fault to produce a disagreement. Checks cover both stateful modes,
  mutation source boundaries and the full suite.
- Include Query.Calm.RowChecks in the Nix harness inputs as well.
  The stateful test reads the source to build each isolated model,
  so having the compiled module in the runtime is insufficient.
  Checks cover the harness source selection and stateful generation.
- Updated the Lean development instructions at the owner's request.
  Proof work can use the LSP with four documents per server. Related
  mechanical edits use a focused Lake build. The pre-commit build
  and PR-level review and verification requirements remain in place.

## Verification on 2026-12-18

The full Nix test reports contain 1,611 tests across 26 suites, with
no failures, errors or skips, in
`/nix/store/y8vgmgh3ykw1pfi3yfg2d0g9qgj9jh4p-belay-test-reports`.
The judge recorded 5,824 agreements, 2,102 unsupported cases and no
disagreement across 62 frozen corpora in
`/nix/store/mjs47qc86ymmi67p3pjlm0686m30m41s-belay-verdict`.

All 72 selected mutation tests passed against the Nix conformance
runtime. The host Nix suite passed 103 tests. All 56 scheduled
checks passed in
`/nix/store/zc5dbz10gsyy91bdhs29l6hw7y6cz30h-belay-scheduled-check-reports`.

### Transaction mutation check after publication

The table mutation job on PR #558 found that changing the transaction
snapshot in the intentionally faulty model broke the proof of
`Connection.afterError_failed` before classification. The theorem and
its proof now live in `Programs.Scripts.ConnectionLaws`. The seven rule
modules that use it import that module. The executable definitions and
the three after-error mutants are unchanged.

The affected rule modules, ownership checks, named after-error mutation
test and `just dev-build` passed. The refreshed Nix reports above include
the new proof module. The complete fingerprint file is byte-identical
to the one from the full verification run.
