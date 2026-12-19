# ADR 0036 Phase 3a PR 6. Mutation status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3a-mutation.task.md) and
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.1, D3, D4 through D6. The preservation baseline is Query at
f33706c6 in [PR #558](https://github.com/vihren-dev/belay/pull/558).

The sources under packages/belay-sqlite-model/Belay/Sqlite/Model
include Mutation/Writes/UpsertRun.lean, Mutation/Ddl/AddColumn.lean,
Mutation/ForeignKeys/Phases.lean and Mutation/Triggers/TriggerRun.lean.

## Progress

- 2026-12-18. Recorded the write and schema behavior, the boundary
  with Query and Execution, and the verification criteria. The
  initial checks cover the task links and the source paths.
- 2026-12-18. Mutation.ForeignKeys now supplies the write state and
  stopping reasons in KeyState, the parent and child comparisons in
  Match, and the per-row changes to the violation counter in Phases.
  These operations need the query row checks but no connection or
  statement runner. ForeignKeyWrites imports Execution directly for Effect.
  Checks cover the compiler import graph, package
  and example boundaries, finder isolation, Lake shake, declaration
  fingerprints and the mutation tables. Clarified when the baseline
  for the final comparison will be available.
- 2026-12-18. Mutation.Writes supplies the row, key, UPDATE, DELETE,
  UPSERT and JSON checks. The counterexample and mutant inputs use
  the new paths. Two checked Verso assertions about stored integers
  and an empty unique key moved to the kernel examples in
  tests/model/Schema/Rows/KeyExamples.lean. Checks cover compiler
  imports, ownership, example isolation, declaration fingerprints,
  Lake shake, mutant source extraction and the affected edit anchors.
- 2026-12-18. Mutation.Writes now supplies the rows of INSERT SELECT,
  INSERT cell evaluation and readiness. Cell.valueAt moved with its
  callers from Query.Calm because it evaluates INSERT cells only.
  InsertCellsLaws proves that literal rows retain their values.
  Mutation.Triggers provides the nested row frame, trigger programs
  and credit for rows of nested writes. Checks cover compiler imports,
  ownership, examples, finder isolation, Lake shake, declaration
  fingerprints and the mutation tables for triggers and counters.
- 2026-12-18. Mutation.ForeignKeys now applies row actions, and
  Mutation.Writes runs each row, including INSERT and replacement
  deletes. LiteralAdmittedRowLaws keeps the row admission proof
  outside the executable imports. The proof uses boundedInteger_iff
  from Values and validRowid_iff, Row.Stored_iff and Row.Aliased_iff
  from Catalog to connect the Boolean check with the four database
  facts. Checks cover compiler imports, package and example boundaries,
  finder isolation, Lake shake, declaration fingerprints and the
  foreign key, counter and pragma mutation tables.
- 2026-12-18. Mutation.Ddl now stores added column defaults, removes
  dropped cells, and checks catalog outlines and selected parents.
  CatalogOutlineLaws uses Catalog.tableAt_eq to compare the entries
  at one position without unfolding the lookup across concepts.
  Checks cover compiler imports, package and example boundaries,
  finder isolation, Lake shake, declaration fingerprints, the
  coverage catalog and the column drop mutation table.
- 2026-12-18. Catalog.TableChangesLaws covers existing tables after
  catalog extension, changing a column description or setting stored
  rows. Mutation.Ddl.AddColumnLaws relates the stored values after
  ADD COLUMN to the extended table, and keeps other tables unchanged.
  Database.table_eq supplies the lookup equation across the boundary.
  Checks cover Lake shake, compiler imports, package and example
  boundaries, finder isolation, declaration fingerprints and affected
  mutation anchors.
- 2026-12-18. Catalog.DropPositionLaws describes the order and new
  positions of the objects and row lists that survive a drop.
  Resolution.Ddl supplies the catalog and key laws for DROP COLUMN.
  Catalog.UniqueKeyLaws gives the equations for keys built from
  columns or indexes and explains how the catalog combines them.
  The four database and foreign key proofs that use the catalog
  changes now import those laws directly. Checks cover compiler
  imports, downstream references, Lake shake, declaration fingerprints,
  package ownership, finder isolation, examples and mutation anchors.
- 2026-12-18. Resolution.Ddl.ColumnDropParentLaws now proves that
  dropping a column preserves parent lookup for a foreign key that
  does not name the changed table. Values provides symmetry of name
  comparison. Catalog.ParentLookupLaws connects lookup to the object
  found, and parent selection to the available indexes. It supplies
  isTrigger_eq, find_named, parentIndexes_eq, parentKey_of_indexes and
  parentLink_eq. Checks cover compiler and downstream imports, Lake
  shake, declaration fingerprints, package ownership, finder isolation,
  examples and mutation anchors.
- 2026-12-18. Catalog.ParentMapLaws and ParentChildrenLaws describe
  how changing child positions affects a foreign key and its parent.
  Resolution.Ddl.ColumnDropForeignLaws applies these facts to the
  surviving keys after DROP COLUMN. ForeignKey.mapColumns_eq and
  CatalogTable.allForeignKeys_eq give the child column update and
  key ordering across the boundary. Checks cover compiler imports,
  downstream proofs, Lake shake, declaration fingerprints, package
  ownership, finder isolation, examples and mutation anchors.
- 2026-12-18. Mutation.Ddl.DropColumnCellLaws now relates cells after
  DROP COLUMN to their original positions and proves preservation of
  rowid distinctness, rowid bounds and row width. Catalog exposes
  rowidsDistinct_iff_nodup, rowidsInRange_iff_forall and rowsWide_iff_forall for those
  properties. Resolution exposes dropPosition_eq and columns_dropColumnAt
  for the position map and the surviving column descriptions. Checks
  cover compiler imports, downstream references, Lake shake, declaration
  fingerprints, package ownership, finder isolation, examples and
  affected mutation anchors.
- 2026-12-18. Mutation.Writes.DatabaseConstraints states the CHECK
  and key constraints that Database.Valid adds to admission and the
  other table facts. DatabaseConstraintsLaws proves that valid databases
  have distinct rowids within each table. ADR 0022 and the preservation
  record point to the definitions. Checks cover compiler imports, Lake
  shake, downstream references, declaration fingerprints, ownership,
  finder isolation, examples and affected mutation anchors.
- 2026-12-18. Expressions.ColumnDropExpr now adjusts column positions
  in an expression. Its laws show that removing an unread column
  preserves the value, fault and JSON subtype. Keeping this operation
  with expression evaluation lets the proof use both definitions
  without exposing either body. Resolution still adjusts catalog
  entries and keys. Forms supplies the traversal and node tests.
  Checks cover compiler imports, Lake shake, declaration fingerprints,
  downstream references, ownership, finder isolation, examples and
  affected mutation anchors.
- 2026-12-18. Mutation.Ddl.DropColumnFactLaws proves that stored
  cells, rowid aliases, NOT NULL, STRICT types and CHECK constraints
  survive a clean drop. Resolution describes the surviving constraints
  and column fields. Catalog states the corresponding predicates for
  each cell and Query gives the equation for evaluating a CHECK.
  Checks cover compiler imports, Lake shake, declaration fingerprints,
  downstream references, ownership, finder isolation, examples and
  affected mutation anchors.
- 2026-12-18. Mutation.Ddl.DropColumnKeyLaws preserves term values,
  partial index filters, key conflicts and uniqueness after a drop.
  Resolution proves that the surviving keys do not read the removed
  column. Query gives the term and filter equations. Checks cover
  compiler imports, Lake shake, declaration fingerprints, downstream
  references, ownership, finder isolation, examples and affected
  mutation anchors.
- 2026-12-18. Mutation.Ddl.OutlineTableLaws and OutlineDatabaseLaws
  show which table facts survive a rename that keeps the catalog
  outline. Catalog characterizes these facts in terms of table lookup
  and the rows at each position. Checks cover compiler imports, Lake
  shake, declaration fingerprints, downstream references, ownership,
  finder isolation, examples and affected mutation anchors.
- 2026-12-18. Mutation.Ddl.OutlineKeyLaws preserves unique keys when
  names change and the catalog outline stays the same. The database
  laws for DROP COLUMN relate a lookup at the affected position to
  the changed table and preserve lookups at all other positions.
  Checks cover compiler imports, Lake shake, declaration fingerprints,
  downstream references, ownership, finder isolation, examples and
  affected mutation anchors.
- 2026-12-18. Mutation.Ddl.DropColumnAdmittedLaws and
  DropColumnValidLaws extend the table facts to every database on
  which the model runs DROP COLUMN. Catalog describes the NOT NULL
  and strict type requirements for all tables. Checks cover compiler
  imports, Lake shake, declaration fingerprints, downstream references,
  ownership, finder isolation, examples and affected mutation anchors.
- 2026-12-18. Catalog.ForeignKeyMapping supplies a parent selection
  for each child and foreign key. Its equations give the child, key
  and selected parent. Query.Calm.ForeignKeySatisfiedLaws proves that
  substituting the selected mapping preserves the row check. Checks
  cover compiler imports, Lake shake, declaration fingerprints,
  downstream references, ownership, finder isolation, examples and
  affected mutation anchors.
- 2026-12-18. Catalog.StoredRows supplies the storage and rowid tests
  shared by writes and admission. Catalog.LiteralPreservationLaws and
  Catalog.DatabaseFactChecksLaws decide the row and database facts.
  Mutation reuses the two directions of the stored row proof.
  The Decidable instances for Database.RowidsDistinct, RowidsInRange,
  RowsWide, RowsStored and RowsAliased return decideEveryTable directly.
  These five predicates expose their EveryTable applications. An iff
  theorem would require a cast in each instance and change the
  computation compared by the preservation check. Checks cover
  kernel decisions, compiler imports, downstream references, Lake shake,
  declaration fingerprints, ownership, finder isolation, examples and
  affected mutation anchors.
- Catalog.ParentSchemaLaws and Query.Calm.RowReferenceLaws separate
  parent selection from the check on stored rows. Even an empty child
  table must have compatible parent schemas. A row check instead uses
  the supplied mapping and the cells that it selects. Catalog describes
  how child positions move. Query characterizes parent lookup and
  proves that moving the same cells preserves its result. Mutation.Ddl
  uses those laws to preserve both facts through renames and column
  drops, including the final stored catalog. The surface imports Model
  and the validity examples require neither of the old fact modules.
  Checks cover kernel decisions, downstream references, fingerprints,
  Lake shake, compiler imports, package ownership, finder isolation,
  examples and the affected mutant anchors.
- Catalog now proves which child links belong to a position, when
  catalog changes keep names unique and which inputs determine
  parent selection. Query.Calm.SelectedReferenceLaws relates a
  supplied compatible mapping to the catalog selection. The new
  ADD COLUMN laws separate parent index and column bounds from
  Mutation's proof about updating stored tables. Catalog also
  provides the lookup lemmas for unique keys after a column is
  added. Checks cover lookup dependencies, module ownership, the
  directory graph, Lake shake, declaration fingerprints, examples,
  finder isolation and affected mutant anchors.
- Query.Calm explains which rows still satisfy foreign keys after
  moving a parent, replacing unrelated rows or deleting a parent
  row. It relates zero violations to the selected row-reference
  fact. Mutation.ForeignKeys relates index lookups to child scans
  under the explicit BLOB and TEXT premises and bounds violations
  by the immediate counter. Catalog, Values, Expressions and
  Resolution supply row identity, storage and affinity laws. Checks
  cover compiler imports, Lake shake, declaration fingerprints,
  examples, finder isolation, the concept graph, downstream
  references and affected mutant anchors.
- Catalog.EveryTableLaws proves how a catalog-dependent property of
  every table survives a change to one list of rows. The write laws
  instantiate it for checked rows and deletions. Mutation.ForeignKeys
  carries these invariants through state updates and errors, and
  gives the counter changes for old and new rows separately. Checks
  cover the compiler graph, Lake shake, declaration fingerprints,
  ownership, finder isolation, examples, downstream references and
  affected mutant anchors.
- Mutation.Writes.ConstraintCheckLaws supplies decidable constraint
  checks. Query.Calm.RowCheckLaws relates the Boolean CHECK result to
  the row predicate. Four database aliases expose their definitions
  so clients can reduce the public decision procedures. Checks cover
  kernel decisions on empty and malformed databases, Lake shake,
  fingerprints, ownership, downstream references and mutant anchors.
- Mutation.Writes now proves the cell, row and table properties of
  UPDATE and the effect of backfilling an appended column. Values
  states that INTEGER storage preserves an integer. Catalog gives
  the equation for appending cells to a row. The proofs use these
  facts and the existing public characterizations of stored and
  aliased rows. Checks cover compiler imports, Lake shake, ownership,
  examples, finder isolation, downstream references, declaration
  fingerprints and affected mutant anchors.
- Catalog.EveryTableLaws specializes the catalog-dependent property
  to a property of tables alone. Catalog.TableChangesLaws covers
  lookup after appending an empty row list. Mutation.Ddl.TableAtomLaws
  describes preservation under deletion, rename and column drop.
  Mutation.Writes.KeysUniqueFrameLaws covers sublists and replacing
  rows under the keys selected by the catalog. Checks cover compiler
  imports, ownership, finder isolation, examples, Lake shake,
  downstream references, declaration fingerprints and mutant anchors.
- Catalog.RowFrameLaws gives the row and shape assumptions that
  preserve distinct and in-range rowids, width, stored form and
  alias values. Mutation.Ddl.AdmittedAtomLaws combines these with
  rename and column-drop facts. Checks cover compiler imports, Lake
  shake, declaration fingerprints, ownership, finder isolation,
  downstream references, affected mutant anchors and the kernel
  examples in AdmittedAtomsStatementExamples.
- Mutation.Triggers now states which invariants nested writes keep
  through trigger programs, including early stops, and through row
  credit accounting. Mutation.ForeignKeys.RowEngineResultLaws handles
  result composition and row lookup in a key state. Checks cover
  Lake shake, compiler imports, ownership, examples, finder isolation,
  downstream references, fingerprints and affected mutant anchors.
- Mutation.Writes proves that DELETE, UPDATE and INSERT keep the
  row engine invariant. RowEngineLaws combines the three results
  by induction on the recursion bound for nested writes. Proofs
  about statement effects stay with the execution code. Checks
  cover compiler imports, Lake shake, declaration fingerprints,
  examples, finder isolation, ownership, downstream references
  and affected mutant anchors.
- Catalog.ConstraintFrameLaws gives the shared row and column
  assumptions for NOT NULL and strict typing. RowLocalAtomLaws
  connects these properties and CHECK constraints to the write
  engine and schema changes. Checks cover compiler imports, Lake
  shake, declaration fingerprints, examples, ownership, finder
  isolation, downstream references and affected mutant anchors.
- Catalog.DatabaseWriteLaws handles conformance after storing rows
  and commutation of writes to different positions. Mutation.Ddl
  covers empty and consecutive column extensions using the public
  equation for appending cells. Checks cover compiler imports, Lake
  shake, declaration fingerprints, ownership, examples, finder
  isolation, downstream references and affected mutant anchors.
- Mutation.ForeignKeys now bounds violations when a row is deleted,
  including a self-reference. Catalog gives the child and parent
  selection equations. Query states how the global violation count
  sums per-link counts. Checks cover compiler imports, Lake shake,
  ownership, finder isolation, examples, downstream references,
  declaration fingerprints and affected mutant anchors.
- Bags.FilterLengthLaws bounds the length of a filtered list using
  a pairwise exclusion property. Query.Calm.RowCheckLaws supplies
  symmetry and transitivity of key-cell conflict. Mutation.Writes
  uses both for the one-row bound on a unique-key lookup. Checks
  cover compiler imports, Lake shake, declaration fingerprints,
  ownership, examples, finder isolation, downstream references and
  affected mutant anchors.
- Expressions now proves how a stored cell compares to an equality
  probe. Values supplies storage and rank facts for numbers, text
  and blobs. Catalog characterizes the Boolean stored-form test.
  The proof no longer needs write operations. Checks cover compiler
  imports, ownership, examples, Lake shake, declaration fingerprints,
  finder isolation, downstream references and affected mutant anchors.
- Mutation.Writes proves that equality lookups on one-column unique
  keys return at most one row, including a partial index when the
  guard implies its filter. Catalog handles declared keys and stored
  cells. Query connects two accepted comparisons to a key conflict.
  Checks cover compiler imports, Lake shake, ownership, examples,
  finder isolation, downstream references, declaration fingerprints
  and affected mutant anchors.
- Catalog relates a unique index to the table's key list. Query
  relates kept rows to the scan filtered by the guard. Mutation
  combines these facts with database validity for pairwise separation
  and lookup bounds under a partial index. Checks cover compiler
  imports, ownership, examples, Lake shake, declaration fingerprints,
  finder isolation, downstream references and affected mutant anchors.
- Mutation.ForeignKeys now proves uniqueness of a matching parent and
  the effect of appending one parent row. The proofs use the public
  lookup, comparison and table equations. A NULL child cannot match
  because comparison preserves NULL. Checks cover imports, Lake shake,
  declaration fingerprints, downstream references, executable closures,
  examples, ownership and affected mutant anchors.
- CountAppendLaws applies the lookup result to the number of violations
  for a single link, including self-references and appends to another
  table. Checks cover the downstream count proof, Lake shake, executable
  imports, ownership, examples, anchors and declaration fingerprints.
- CountInsertLaws, SelfLookupLaws and InsertBoundLaws relate a physical
  insert to the global violation count and the engine's counter bound.
  The self-parent proof uses a new Expressions equation identifying
  BINARY comparison with value comparison. The delete proof imports
  its counter bound directly. Checks cover dependency closure, downstream
  references, Lake shake, declaration fingerprints, ownership, examples
  and affected mutant anchors.
- EngineFactsLaws defines the foreign key invariant and its comparison
  premises. TriggerRunLaws explains what happens when no trigger fires.
  Checks cover downstream write proofs, Lake shake, declaration
  fingerprints, import closure, ownership, examples and mutant anchors.
- RowAgreementLaws and RowPermutationLaws describe when the foreign
  key checks see the same cells and how permutation preserves the
  violation count. Replacements now import row replacement directly.
  The nested counter and trigger proofs name the counter run they use.
  Checks cover downstream references, executable imports, Lake shake,
  declaration fingerprints, ownership, examples and mutant anchors.
- Replacement frames and stale lookups now use the public equations for
  table contents and foreign key checks. Catalog identifies the columns
  behind a parent key, Resolution proves which columns the UPDATE planner
  skips, and Mutation proves agreement on the omitted comparisons.
  The alias proof uses folded-name equality to retain its original axioms.
  Checks cover declarations and axioms, imports, Lake shake, ownership,
  examples, downstream references and affected mutant anchors.
- Mutation.Writes.AdmittedRowLaws establishes the write laws for rowids,
  width, stored values and aliases. Mutation.ForeignKeys.CountReplaceLaws
  uses the stored-row law for the intermediate deletion and permutation
  for the final count. Checks cover declarations, imports, Lake shake,
  ownership, examples, downstream references and affected mutant anchors.
- CountSelectionLaws cancels the checks skipped by UPDATE.
  UpdateBoundLaws combines the old and new row phases with this
  cancellation to prove the global counter bound. Checks cover imports,
  Lake shake, declaration fingerprints, ownership, examples, downstream
  references and affected mutant anchors.
- Catalog.SupportedNameLaws and TableSupportLaws supply supported-name,
  table and alias facts. Resolution.Write.AssignmentCoverageLaws uses
  list induction over the assignment fold so it can state which columns
  change independently of Mutation. Mutation.ForeignKeys now combines
  assignment evaluation with action and change coverage. Checks cover
  the UPDATE proofs, imports, declarations and affected mutant anchors.
- Catalog.CatalogValidLaws and ParentSelectionLaws show how existing
  lookups survive catalog extension. Catalog.UniqueKeyLaws classifies
  keys after an append. Mutation.Ddl.KeysUniqueCreateLaws uses that
  classification for CREATE. Statement clients import their execution
  effects directly. Checks cover the clients, downstream declarations,
  Lake shake, fingerprints, ownership, examples and mutant anchors.
- CREATE adds no rows to an existing table. Catalog.ParentSchemaAppendLaws
  proves the parent schema case and Mutation.ForeignKeys.CreateFrameLaws
  uses the Query row and lookup equations to prove the row case.
- WorkConditionsLaws states the conditions on trigger steps and foreign
  key actions. Triggers.ForeignKeyCounterLaws, CounterCreditLaws and
  ForeignKeys.NestedCounterLaws cover nested work, including FAIL.
  The SQL effect theorem stays with execution. Checks cover CREATE,
  trigger and nested clients, Lake shake, declaration fingerprints,
  imports, ownership, examples and affected mutant anchors.
- WriteConditionsLaws packages the conditions for the row engine.
  Resolution.Write.RowWidthLaws and WriteResolutionCatalogLaws give
  the INSERT width rule and the catalog effect of write preparation.
  NamesSpecScript now imports script resolution directly. Checks cover
  the resolution clients, model root, imports and declaration fingerprints.
- Mutation.Writes.PlainScanProductionLaws describes the source rows
  available to INSERT SELECT. Query.Eval.PlainScanLaws exposes the
  no-order, no-DISTINCT and no-aggregate cases and the projection of
  scan rows. Checks cover CopyProductions, the model root, Lake shake,
  downstream imports, ownership, examples, anchors and fingerprints.
- PlainInsertLaws describes row insertion and parameter binding with
  the expression lookup equation. StoredPositionLaws keeps the row
  position bounds with Catalog. The admitted write clients use
  ConstraintCheckLaws for distinct rowids and TableSupportLaws for
  the alias. Checks cover INSERT, UPDATE, UPSERT, script clients,
  import dependencies, Lake shake, fingerprints, examples and anchors.
- ValidSelectionLaws gives the selected parent bounds for ADD COLUMN.
  AddColumnLaws now gives the stored default and table preservation
  cases using the catalog lookup law for a missing table. Checks cover
  the schema clients, imports, Lake shake, declaration fingerprints,
  model ownership, examples and the affected mutant anchors.
- Database.keys now lives in Catalog.DatabaseKeys. Catalog.KeyReadLaws
  and ValidKeyReadLaws give read bounds for unique keys and CHECKs.
  Mutation.Ddl.AddColumnKeyLaws uses these bounds to preserve pairwise
  uniqueness. AddColumnConditionsLaws states the constraints on a new
  cell and its default. Statement effects remain in the SQL layer.
  Checks cover ADD COLUMN clients, the admitted schema example,
  imports, fingerprints, Lake shake, ownership and affected anchors.
- Catalog.AddColumnSupportLaws and ValidSetLaws give lookup and
  support preservation for a catalog entry replacement. The schema
  example imports the Catalog interface. TriggerSearchLaws keeps a
  table lookup unchanged under CREATE TRIGGER. StoredPositionLaws
  relates catalog positions to table rows. Checks cover the schema
  examples, affected callers, imports, Lake shake and fingerprints.
- Catalog.RowsShapedLaws handles row positions and lookup under DROP.
  Mutation.Ddl.AddColumnLaws handles the shape of the database after
  adding a column. Catalog.DropKeyLaws characterizes surviving keys,
  so Mutation.Ddl.KeysUniqueDropLaws can apply the uniqueness frame
  law without unfolding the catalog. Statement clients import their
  execution rules directly. Checks cover downstream references,
  package ownership, examples, anchors, Lake shake and fingerprints.
- Catalog.ValidDropLaws and RowsShapedLaws give catalog validity and
  table lookup after DROP. Query supplies the row-frame rule for
  located parents. Mutation.ForeignKeys.DropFrameLaws applies it
  to retained children. Checks cover the schema example, the Lake
  build of affected modules and clients, imports, anchors and fingerprints.
- Catalog.CreateTableLaws supplies the CREATE TABLE proofs and
  Conforms_iff. Mutation.Ddl.AdmittedAddColumnLaws now owns column
  admission and conformance after ADD COLUMN. Catalog.ColumnAppendLaws
  supplies column positions and Catalog.DatabaseLaws exposes Table.project_eq
  for Mutation.Ddl.ProjectionLaws. Checks cover affected clients in
  a focused Lake build, Lake shake, downstream imports, ownership,
  executable headers, anchors and declaration fingerprints.
- Catalog.TableByNameLaws tracks the table found after catalog edits.
  Mutation.Writes.DeleteScanLaws relates scans to DELETE. Query owns
  equality of projected rows with a rowid alias. The filterRows_eq
  and conditionKeeps_eq equations expose the needed behavior without
  opening the underlying definitions. Checks cover script clients,
  RowFilterCases, imports, Lake shake and declaration fingerprints.
- Mutation.Writes now supplies RowCheckOrder, TableFailure,
  ConstraintMessages, UpdateFailure and WriteFailure. Separate laws
  connect candidate messages to failing checks on INSERT, UPSERT and
  UPDATE. Statement dispatch and execution messages stay outside
  Mutation.Exec. Checks cover ExecutionMessages, FailingConstraintLaws,
  Lake shake, ownership, executable imports, anchors and fingerprints.
- Catalog.StoredCellLaws now gives the affinity rule for copying rows.
  Mutation.Ddl.AppendCellsLaws covers arbitrary backfill cells and
  uses the catalog and expression laws for old cells and checks.
  Catalog.ParentSchemaDropLaws transports parent selection, Query
  relates NULL keys to empty parents, and Mutation.ForeignKeys.DropFrameLaws
  covers surviving children under DROP. Checks cover CopyCompatibility,
  DerivedColumnUpdateRun, ForeignKeyDropEngine, the three concept
  interfaces, imports, Lake shake, anchors and fingerprints.
- BackfillScanLaws and DerivedColumnTableLaws connect the stored
  result of an UPDATE to the projected rows after a migration.
  Query owns the context rule for statements without subqueries.
  EvalContext.RowFree.withBindings exposes independence of the outer
  row after changing bindings. Catalog.createTrigger_eq exposes the
  appended entry. StoredPositionLaws now owns tableAt_of_findTable.
  Checks cover the derived-column scripts, statement clients and
  catalog changes, imports, Lake shake, ownership and fingerprints.
- Mutation.Writes.ValidityFailureLaws identifies the first invalid
  database property with the same decision instances as the validity
  checks. The surface guide and DbBangChecks point to the new module.
  Checks cover Mutation, Lake shake, ownership, imports, anchors and
  declaration fingerprints.
- InsertSelectRows supplies the values written from a query, the
  collection decision and candidate transfer rowids. Statement outcome
  and transfer readiness still use the execution layer. Two mutant
  edits now target the collection and projection checks in their new
  module. Checks cover StatementStep, copy counterexamples, imports,
  changed source anchors, Lake shake and declaration fingerprints.
- UpsertKeyLaws, UpsertConstraintLaws, UpsertRowLaws, UpsertOriginLaws
  and UpsertSummaryLaws separate row guarantees from statement results.
  AdmittedAtomsUpsertExamples imports the Mutation interface. Checks
  cover that example, RowLocalStatement, admitted rows, Lake shake,
  downstream imports, ownership and declaration fingerprints.
- UpsertInsertedLaws and UpsertBoundedLaws connect fresh insertions
  to successful UPSERTs. PlainInsertLaws owns inserted_shape.
  InsertFitsLaws and CopyInsertLaws give the premises for loading rows
  into an empty table with an integer alias. Checks cover CopyRun,
  InsertSelectSuccess, PlainInsertSuccess, TableAtomWrites, imports,
  Lake shake, package ordering and fingerprints.
- GroupKeyConflictLaws connects single-column groups to unique keys.
  LiteralInsertFitsLaws uses Database.keys_eq and CatalogTable.alias_integer
  to check a batch against a valid database through the catalog API.
  Checks cover PlainInsertSuccess, the concept interfaces, Lake shake,
  downstream imports, ownership, edit anchors and fingerprints.
- CopyRowLaws establishes the inserted values for an identity projection.
  Query owns the scan and result laws in CopyScanOrdersLaws, including
  the fact that an absent filter has no OR condition. CopyProductionLaws
  and CopyCompatibilityLaws use those facts and the public table predicates
  to justify copying into an empty table. Updated the rebuild clients.
  Focused checks covered CopyRun, Lake shake, downstream imports, ownership,
  executable imports, edit anchors and inherited fingerprints.
- Resolution owns constraint-key membership. Query relates checked indexes
  to unique keys and characterizes row and cell failures. Mutation links
  the cell conditions to LiteralData and the table constraints. Checks
  covered IntegrityCheckTables, both concept interfaces, Lake shake,
  downstream imports, ownership, executable imports, edit anchors and
  inherited fingerprints.
- Query.Calm.ForeignKeyCheckLaws relates PRAGMA foreign_key_check
  to table and database references using Database.RowReferencesHold_iff.
  Checks covered the pragma query, facade, Lake shake, downstream imports,
  executable imports, ownership, edit anchors and inherited fingerprints.
- EntryConflictLaws and CheckResultLaws describe index conflicts,
  scan order and the success row. Mutation.Writes.IntegrityCheckKeyLaws,
  IntegrityCheckTableLaws and IntegrityCheckLaws connect those checks
  to write-side equality, uniqueness and database validity. Catalog and
  Resolution own the primary-key membership and alias facts. Checked the
  concept facades, downstream imports, Lake shake, ownership, executable
  imports, edit anchors and inherited fingerprints.
- Resolution separates foreign-key pragma preparation from the query.
  Forms supplies the result width and Query proves the source and calm
  laws. The column proof uses individual expression equations to preserve
  the inherited axiom set. AdmittedInsertRowLaws establishes width, stored
  cells and rowid aliases for appended rows. Verified the statement and
  insertion clients, facades, imports, Lake shake, ownership, edit anchors
  and inherited fingerprints.
- PlainScanLaws relates a source row to its integer alias. Catalog
  now owns key bounds and index support. Resolution proves that resolving
  index terms respects those bounds and that creating an index preserves
  catalog validity. Verified the IN subquery examples, the statement
  resolution facts, concept imports, Lake shake, ownership, edit anchors
  and inherited fingerprints.
- CREATE TRIGGER and CREATE VIEW validity now use Catalog append laws.
  DROP resolution uses the closure facts for tables, indexes and triggers.
  The branch includes the Query fix that separates the connection proof.
  Checks covered statement resolution, the affected script rules, Lake
  shake, downstream imports, facades, ownership, executable imports,
  edit anchors and inherited fingerprints.
- AddColumnValidLaws packages ADD COLUMN resolution with the column
  name and default-value facts. It uses the catalog affinity equation
  and the reserved-name test on folded bytes. Statement resolution,
  facades, downstream imports, Lake shake, ownership, executable imports,
  edit anchors and inherited fingerprints passed the focused checks.
- CREATE TABLE resolution carries column layouts, key bounds and rowid
  alias facts through constraint processing and generated columns. Catalog
  supplies type, deferral, spelling and support laws. Verified the resolver
  examples and IN subquery examples, statement resolution, rename outline,
  facades, imports, Lake shake, ownership, edit anchors and inherited
  fingerprints against the refreshed Query parent.
- Moved CREATE name checks, DROP resolution, and trigger and view
  definitions to Resolution. Catalog exposes the view and trigger
  constructor equations. The focused Lake build, dependency checks,
  Lake shake, ownership and anchor tests passed. All inherited
  declaration fingerprints matched the Query parent.
- Catalog now proves that an empty drop changes nothing. Mutation
  states CREATE INDEX success conditions and proves rename outline
  preservation using Resolution equations. Catalog supplies name
  and position lookup laws and the INTEGER rowid spelling fact for
  Resolution's pragma_table_info metadata proofs. The focused builds,
  downstream dependency checks, Lake shake, ownership, anchors and
  inherited fingerprint comparison passed.
- Resolution now handles the successful DROP COLUMN and rename cases,
  backfill UPDATE and trigger selection, catalog effects, uniqueness
  of names and single-statement forms. A rename carries its original
  catalog edit so Mutation can prove outline preservation. Checked
  the derived-column script and Belay query and SQL diagnostics callers.
- Catalog owns admission conditions and empty-database facts. Mutation
  combines them with the four independent constraint conditions to
  prove validity. Checked AdmittedRunsExamples, ValidAtomsExamples and
  AdmittedRunsConditionExamples through the public Mutation module.
  The focused Lake builds, Lake shake, ownership, downstream references,
  import isolation, edit anchors and inherited fingerprints passed.
- Mutation.Ddl.TableExtensionLaws now proves that extending a schema
  preserves rowids, old values, named and positional projections and
  keys. Catalog proves conformance of the empty database for a valid
  catalog. The statement execution proof remains with step. Checked
  the affected scripts, imports, anchors, ownership, Lake shake and
  inherited declaration fingerprints.
- Updated AGENTS.md to delegate routine work on disjoint files in
  parallel. The lead handles integration, shared builds, architecture
  and complex proof repairs. Unresolved tasks return to the lead
  after two attempts.
- Catalog now proves index support and foreign key selection across
  schema edits. Mutation.Ddl handles the row conditions of ADD COLUMN
  and preservation of NOT NULL, strict typing and CHECK constraints.
  Verified the owner and client builds, RowLocalExamples, ValidAtomsExamples,
  AdmittedRunsConditionExamples, Lake shake, ownership, anchors, inherited
  fingerprints and just dev-build.
- Moved foreign key counter bounds for nested inserts, updates and
  deletes into Mutation.ForeignKeys. Mutation.Writes now owns the
  row engine's admission and unique key facts. Checks included focused
  builds, Lake shake, ownership and anchor tests, the inherited
  fingerprint comparison and just dev-build.
- Moved row replacement and foreign key frame proofs to Catalog and
  Query. Mutation owns write readiness, INSERT SELECT transfer under
  write rules, and the parent schema and constraint candidate laws.
  Statement transitions and connection counters stay with Execution.
  Checked the changed modules and callers with Lake, ran Lake shake
  across the PR, and exercised model ownership, finder isolation,
  example imports, the concept DAG, edit anchors, mutation edits,
  guard and obligation tests, model fingerprints and just dev-build.
  The Query baseline now follows the connection proof fix in PR #558.
- Updated the proof and API records and SELECT source map to reference
  the new declaration owners. Added proof sketches for catalog edits,
  check results, rename projections and readiness. The public documentation
  check flagged an ordinary docstring for the foreign key check width,
  so Forms.PragmaWidthLaws now enables Verso. Checks included the affected
  Lake targets, tests/docs_test.py, model link targets and just dev-build.
- Corrected the clock mutant for INSERT defaults after moving
  Resolved.Cell.valueAt to Mutation/Writes/InsertCells. The target
  edit and its authored case are unchanged. Checked the clock guard,
  all source edit anchors, named test selection and just dev-build.

## Preservation and ownership

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3a-mutation-preservation.json) records the
Query baseline at f33706c6. The Nix fingerprint inventory contains
15,023 declarations. All 14,844 inherited rows match exactly, including
visibility, normalized types, proof-erased values, constructor signatures
and axiom sets. No declaration was hidden, removed or transferred to
examples. The inventory digest is
`e2938f52b11a7c3baba914e7e026d26639bf54c6cd7c1c4c2bb6614abe9b9c05`.
The Nix outputs are
`/nix/store/z3d59vkrcb0rpaziqd384bclirjj33kl-belay-declaration-fingerprints`
and `/nix/store/a3r80cpbk9d675k1px202h69c6f8yfmh-belay-declaration-preservation`.

The additions are 176 exported theorems, two private theorems and
one proposition, RenameResolution. The proposition carries either a
prepare error or the original rename request and catalog edit.
This lets Mutation prove the resulting table outline without exposing
resolution internals. The new theorems supply facts about lookup,
row storage and uniqueness, foreign key selection, expression values,
integrity checks and the effects of individual catalog edits. Their
clients include DDL validity, row invariants and trigger counter proofs.
The Nix public documentation check covered all 7,531 authored entries.

The Nix dependency report loaded all 1,791 selected modules.
Mutation.Exec reaches 434 model modules, 29 under Mutation and none
ending in Laws. The compiled type and body references from 2,099
source definitions and computational instances reach every one of
the 37 source proofs, including six private proofs and three proof
instances. The audit excludes 24 generated projections.
The report and public documentation inventory are in
`/nix/store/bx7d0p3fz6pgmhqmjnvxl6qlq35ww0yj-belay-theorem-dependencies`
and `/nix/store/frpxhc9h273v9w2jf54b81f4a4aab97f-belay-public-documentation-1`.
Checks also included just dev-build and comparison against the committed
manifest generated from the Query and Mutation inventories.

### Review follow-up

Claude reviewed the complete change against the Query branch in
`20261218T112443Z-620a8748`. All nine findings are resolved. The
isolated ownership test now imports the current structural proof owners.
The documentation names the moved modules and describes their current
responsibilities. The focused Lake build, isolated ownership test and
documentation tests passed. No proof or runtime logic changed.

### Verification follow-up

The source suite caught a module name containing a retired ADR 0008
identifier. Renamed that Catalog module to TypeAffinityLaws and updated
its imports and Lake entry. Its declarations are unchanged. The focused
Lake build, resolution cleanup tests and just test-source passed with
the original cleanup rule intact.

### Delegation

Updated AGENTS.md to delegate substantial, independently verifiable
batches on disjoint files. The lead handles shared builds, integration
checks, complex proofs and architectural decisions.

### Generated mutation cases

The full suite exposed a missing name in the generated Lean module
for stateful cases. Its private LiteralData namespace now opens
the production Catalog storage predicate explicitly. The focused
error-seeking case passed with the original mutation assertions.
The Nix packages suite also passed when run separately after a
timeout during concurrent compilation.

### Verification policy

Mutation testing is now an optional coverage audit. ADR 0036 D6.1
still requires synchronizing paths when moving modules. The task
retains that requirement and drops the separate mutant test run.
The isolated surface checks passed with the original timeouts.

The full suite and frozen-corpus verdict passed after review fixes.
The Nix reports are `/nix/store/crsjxwnlh740fgis9951ahmmwgpffgq6-belay-test-reports`
and `/nix/store/vylg5mm0lvray64wn8b7lnnambaljyqa-belay-verdict`.
Both end-of-task checks (`just test-nix` and `just test-scheduled-checks`)
passed. The optional mutation audit was omitted.
