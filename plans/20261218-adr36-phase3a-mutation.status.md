# ADR 0036 Phase 3a PR 6. Mutation status

Created 2026-12-18. IN PROGRESS.

See the [task](20261218-adr36-phase3a-mutation.task.md) and
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.1, D3, D4 through D6. The preservation baseline is Query at
9e9a7474 in [PR #558](https://github.com/vihren-dev/belay/pull/558).

The sources under packages/belay-sqlite-model/Belay/Sqlite/Model
include Schema/Writes/UpsertRun.lean, Schema/Columns/Database.lean,
Schema/ForeignKeys/ForeignKeyPhases.lean and Schema/Triggers/TriggerRun.lean.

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
