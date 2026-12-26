module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep

public section

set_option doc.verso true

/-! SQLite 3.51.0 compares the source and destination schemas before it emits
a raw record copy. The statement supplies the syntax, table identity, trigger
and connection checks separately. See {lit}`xferOptimization` and
{lit}`xferCompatibleIndex` in {lit}`insert.c`. -/

namespace Belay.Sqlite.Model

/-- Can the catalog justify a raw record transfer? For example, a source
with fewer columns gives {lit}`no`. When the two paths can differ, treat
{lit}`uncertain` as a coverage gap. -/
inductive TransferEligibility where
  /-- A required comparison fails. Use ordinary insertion. -/
  | no
  /-- Every required comparison succeeds. Check destination emptiness if requested. -/
  | yes
  /-- SQLite needs information that the catalog does not retain. -/
  | uncertain
  deriving Repr, DecidableEq

namespace TransferEligibility

/-- Any known mismatch suffices to rule out transfer, even if a different
part of the schema has an unknown comparison. -/
private def required (tests : List TransferEligibility) : TransferEligibility :=
  if tests.contains .no then .no else if tests.contains .uncertain then .uncertain else .yes

/-- A raw copy preserves the stored column without applying the target
affinity. Only the first default may differ. The exact generated expression
before resolution is unavailable. -/
private def columnMatch (i : Nat) (src dst : CatalogColumn) : TransferEligibility :=
  if src.affinity != dst.affinity || src.collation != dst.collation ||
      (src.collation == .binary && src.explicitCollation != dst.explicitCollation) ||
      (dst.notNull && !src.notNull) ||
      src.generated.map GeneratedColumn.stored != dst.generated.map GeneratedColumn.stored then .no
  else if dst.generated.isSome then .uncertain
  else if i > 0 && src.defaultValue.map ColumnDefault.sourceText != dst.defaultValue.map ColumnDefault.sourceText
    then .no
  else .yes

/-- The order and width of an index record matter for byte copies.
Keep the conflict clause separate from uniqueness. SQLite distinguishes
a UNIQUE constraint without a clause from an explicit ABORT. -/
private structure Layout where
  /-- Participating key fields, in index order. -/
  terms : List IndexKey
  /-- Total number of fields, including the row locator or the stored data. -/
  width : Nat
  /-- Whether the key must be unique. -/
  unique : Bool
  /-- The written algorithm, or ABORT for CREATE UNIQUE INDEX. -/
  algorithm : Option ConflictAlgorithm
  /-- A partial index needs comparison of the original WHERE expressions. -/
  filtered : Bool

/-- SQLite appends the rowid to a secondary index, or the primary key
fields missing at their own collation on a WITHOUT ROWID table. Its primary
index contains the row, excluding virtual generated columns. -/
private def layout (table : CatalogTable) (terms : List IndexKey) (unique : Bool)
    (algorithm : Option ConflictAlgorithm) (primary filtered : Bool) : Layout :=
  let width := if !table.withoutRowid then terms.length + 1
    else if primary then table.columns.countP fun column => !column.generated.any (fun g => !g.stored)
    else
      let key := UniqueKey.ofColumns table.columns table.primaryKey
      terms.length + key.terms.countP fun k =>
        !terms.any fun t => t.term == k.term && t.collation == k.collation
  { terms, width, unique, algorithm, filtered }

/-- Include explicit indexes and indexes created for constraints. A rowid
alias does not add an index. -/
private def layouts (catalog : Catalog) (position : Nat) (table : CatalogTable) : List Layout :=
  let primary := if table.primaryKey.isEmpty || table.rowidAlias.isSome then [] else
    let terms := (UniqueKey.ofColumns table.columns table.primaryKey).terms
    [layout table (terms.map fun term => { term with descending := table.primaryKeyDescending })
      true table.primaryKeyAlgorithm true false]
  let uniques := table.uniqueKeys.mapIdx fun i positions =>
    layout table (UniqueKey.ofColumns table.columns positions).terms true
      (table.uniqueAlgorithms.getD i none) false false
  let declared := catalog.filterMap fun object => match object.entry with
    | .index index => if index.table == position then
        some (layout table index.keys index.unique (if index.unique then some .abort else none)
          false index.filter.isSome)
      else none
    | .table _ | .view _ | .trigger _ => none
  primary ++ uniques ++ declared

/-- Compare key positions, directions and collations. Resolution can
identify expressions that SQLite distinguishes during preparation. -/
private def termMatch (src dst : IndexKey) : TransferEligibility :=
  if src.descending != dst.descending || src.collation != dst.collation then .no else
  match src.term, dst.term with
  | .column i, .column j => if i == j then .yes else .no
  | .expression _, .expression _ => .uncertain
  | .column _, .expression _ | .expression _, .column _ => .no

/-- A partial or expression index may require source syntax that the
resolved key does not retain. -/
private def layoutMatch (src dst : Layout) : TransferEligibility :=
  if src.width != dst.width || src.unique != dst.unique || src.algorithm != dst.algorithm ||
      src.terms.length != dst.terms.length || src.filtered != dst.filtered then .no
  else required ((if src.filtered then .uncertain else .yes) ::
    (src.terms.zip dst.terms).map fun (a, b) => termMatch a b)

/-- A single matching source suffices. Extra indexes on the source do
not disqualify an otherwise compatible pair of tables. -/
private def hasSource (sources : List Layout) (dst : Layout) : TransferEligibility :=
  let results := sources.map fun src => layoutMatch src dst
  if results.contains .yes then .yes else if results.contains .uncertain then .uncertain else .no

/-- Only target checks require agreement. Identical source text and
resolved conditions suffice. Different spellings can still describe
the same SQLite expression tree. -/
private def checkMatch (src dst : List CheckConstraint) : TransferEligibility :=
  if dst.isEmpty then .yes else if src.length != dst.length then .no
  else if (src.zip dst).all fun (a, b) =>
      a.condition == b.condition && a.source.isSome && a.source.map CheckText.text == b.source.map CheckText.text
    then .yes
  else .uncertain

end TransferEligibility

open TransferEligibility in
/-- Compare the two schemas of a syntactic transfer candidate. Supply
the catalogs and table positions in their respective schemas. Use
{lean}`(none : Option ConflictAlgorithm)` for a plain INSERT and set
{lit}`foreignKeys` according to the connection.

The second result tells whether SQLite also tests destination emptiness.
For example, a destination with a unique index must be empty. When that
test fails, ordinary insertion applies even if schema compatibility is
uncertain. Before using this result, exclude self-copies, active INSERT
triggers and statements that request change rows. -/
def transferEligibility
    (sourceCatalog : Catalog) (sourcePosition : Nat) (source : CatalogTable)
    (targetCatalog : Catalog) (targetPosition : Nat) (target : CatalogTable)
    (algorithm : Option ConflictAlgorithm) (foreignKeys : Bool) : TransferEligibility × Bool :=
  if source.withoutRowid != target.withoutRowid || source.columns.length != target.columns.length ||
      source.rowidAlias != target.rowidAlias || (target.strict && !source.strict) ||
      (foreignKeys && !target.allForeignKeys.isEmpty) then (.no, false) else
  let inherited := if target.rowidAlias.isSome then target.primaryKeyAlgorithm.getD .abort else .abort
  let policy := algorithm.getD inherited
  let indexes := layouts targetCatalog targetPosition target
  let needsEmpty := (target.rowidAlias.isNone && !indexes.isEmpty) || indexes.any (·.unique) ||
    (policy != .abort && policy != .rollback)
  let columns := (source.columns.zip target.columns).mapIdx fun i (a, b) =>
    columnMatch i a b
  let keys := indexes.map (hasSource (layouts sourceCatalog sourcePosition source))
  let result := required (checkMatch source.allChecks target.allChecks :: (columns ++ keys))
  (result, needsEmpty)

end Belay.Sqlite.Model
