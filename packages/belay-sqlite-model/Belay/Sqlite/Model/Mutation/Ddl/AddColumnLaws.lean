module

public import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
public import Belay.Sqlite.Model.Catalog.Exec
public import Belay.Sqlite.Model.Catalog.KeyReadLaws
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Catalog.TableMutationLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.DropShapeLaws
import Belay.Sqlite.Model.Catalog.ParentMapLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.ContextLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Resolution.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! The statement preservation proofs use these facts about table lookup,
row shape and table properties after ADD COLUMN. -/

namespace Belay.Sqlite.Model

/-- For every database, position, column and value function: if the view has a table at the
position, then after {name}`Database.extendColumn` the view has that table with the column
appended ({name}`Table.extendColumns`). Proof sketch: the catalog entry gets the column
({name}`Catalog.tableAt_addColumn_same`) and {lit}`List.modify` appends the stored value
to each row at the position. -/
theorem Database.table_extendColumn {database : Database} {position : Nat} {table : Table}
    (column : CatalogColumn) (value : Row → Value) (present : database.table position = some table) :
    (database.extendColumn position column value).table position = some (table.extendColumns [(column, value)]) := by
  rw [Database.table_eq] at present ⊢
  cases h : database.catalog.tableAt position with
  | none => simp [h] at present
  | some old =>
    simp only [h, Option.map_some, Option.some.injEq] at present
    subst present
    simp only [Database.extendColumn, Catalog.tableAt_addColumn_same column h, Option.map_some, Option.some.injEq,
      Table.extendColumns, List.getD_eq_getElem?_getD, List.getElem?_modify]
    cases database.rows[position]? <;> simp

/-- For every database, two distinct positions, column and value function,
{name}`Database.extendColumn` at one position leaves the view at the other position
unchanged. Proof sketch: the catalog entry and the row list at the other position are
unchanged by {lit}`List.set` and {lit}`List.modify`. -/
theorem Database.table_extendColumn_other (database : Database) {position other : Nat} (column : CatalogColumn)
    (value : Row → Value) (distinct : other ≠ position) :
    (database.extendColumn position column value).table other = database.table other := by
  simp [Database.table_eq, Database.extendColumn, Catalog.tableAt_addColumn_other _ column distinct,
    List.getD_eq_getElem?_getD, Ne.symm distinct]

/-- Every ordinary addition is a constant row extension. Proof sketch: unfold the specialization. -/
theorem Database.addColumn_eq (database : Database) (position : Nat) (column : CatalogColumn) (value : Value) :
    database.addColumn position column value = database.extendColumn position column (fun _ => value) := by rfl

/-- At every occupied target an ordinary addition appends the same default to each row.
Proof sketch: specialize {name}`Database.table_extendColumn` to a constant function. -/
theorem Database.table_addColumn {database : Database} {position : Nat} {table : Table}
    (column : CatalogColumn) (value : Value) (present : database.table position = some table) :
    (database.addColumn position column value).table position = some (table.appendColumns [(column, value)]) := by
  exact Database.table_extendColumn column (fun _ => value) present

/-- For every database, position, column and row function, the catalog after
{name}`Database.extendColumn` equals {name}`Catalog.addColumn` on the old catalog at that
position with that column. The row function has no effect on the catalog.
Proof sketch: project the catalog field. -/
theorem Database.extendColumn_catalog (database : Database) (position : Nat) (column : CatalogColumn)
    (value : Row → Value) : (database.extendColumn position column value).catalog =
      database.catalog.addColumn position column := by rfl

/-- For every table, appending no columns gives the same table, including its
rows and keys. The proof unfolds the table and row operations. -/
theorem Table.appendColumns_nil (table : Table) : table.appendColumns [] = table := by
  cases table
  simp [Table.appendColumns, Table.extendColumns, Row.appendValues_eq]

/-- For every table and two column/value lists, consecutive extensions equal one
extension by their concatenation. The proof distributes row mapping over append. -/
theorem Table.appendColumns_append (table : Table) (first second : List (CatalogColumn × Value)) :
    (table.appendColumns first).appendColumns second = table.appendColumns (first ++ second) := by
  simp [Table.appendColumns, Table.extendColumns, Row.appendValues_eq, List.map_map,
    List.append_assoc, Function.comp_def]

/-- For every table with wide rows, column, value function, row, position, column and cell: if the row is a
row of the table with the column appended ({name}`Table.extendColumns`), and the new table has the
column and the cell at the position, the row is a row of the table with the new cell computed from that old row
appended, and either the old table has the same column and the old row the same cell at the
position, or the column is the new column and the cell is its stored new cell
({name}`Value.store` with the affinity of the column). Proof sketch: a position below the width
reads the old column and the old cell; the position of the width reads the new ones; no cell is
past it. -/
theorem Table.extendColumns_cases {table : Table} (wide : table.RowsWide) {column : CatalogColumn} {value : Row → Value}
    {row : Row} (member : row ∈ (table.extendColumns [(column, value)]).rows) {position : Nat}
    {atColumn : CatalogColumn} {atValue : Value}
    (hasColumn : (table.extendColumns [(column, value)]).shape.columns[position]? = some atColumn)
    (hasValue : row.values[position]? = some atValue) :
    ∃ old ∈ table.rows, row = old.appendValues [Value.store column.affinity (value old)] ∧
      ((table.shape.columns[position]? = some atColumn ∧ old.values[position]? = some atValue) ∨
        (atColumn = column ∧ atValue = Value.store column.affinity (value old))) := by
  simp only [Table.extendColumns, List.map_cons, List.map_nil, List.mem_map] at member hasColumn
  obtain ⟨old, inOld, rfl⟩ := member
  refine ⟨old, inOld, rfl, ?_⟩
  have width := wide.length_eq inOld
  simp only [Row.appendValues_eq] at hasValue
  by_cases below : position < table.shape.columns.length
  · rw [List.getElem?_append_left below] at hasColumn
    rw [List.getElem?_append_left (width ▸ below)] at hasValue
    exact .inl ⟨hasColumn, hasValue⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt below)] at hasColumn
    rw [List.getElem?_append_right (width ▸ Nat.le_of_not_lt below)] at hasValue
    cases rest : position - table.shape.columns.length with
    | zero => simp_all
    | succ _ => simp_all

/-- For every atom, database, target, column and value function: if every table of the database has the
atom, and the atom holds for the table at the target with the column appended
({name}`Table.extendColumns`), every table of the database after {lit}`Database.extendColumn` has it.
Proof sketch: the table at the target is the old table with the column appended
({name}`Database.table_extendColumn`), every other table is the same
({name}`Database.table_extendColumn_other`), and a target without a table has no table after the
ADD COLUMN either. -/
theorem Database.EachTable.addColumn {atom : Table → Prop} {database : Database} (every : database.EachTable atom)
    (target : Nat) (column : CatalogColumn) (value : Row → Value)
    (appended : ∀ table, database.table target = some table → atom (table.extendColumns [(column, value)])) :
    (database.extendColumn target column value).EachTable atom := by
  apply (Database.EveryTable_iff _ _).mpr
  intro position table present
  by_cases same : position = target
  · subst same
    cases found : database.table position with
    | none =>
      exfalso
      have absent : database.catalog.tableAt position = none := by simpa [Database.table_eq] using found
      have still := Catalog.tableAt_addColumn_none column absent
      simp [Database.table_eq, Database.extendColumn, still] at present
    | some old =>
      rw [Database.table_extendColumn column value found, Option.some.injEq] at present
      subst present
      exact appended old found
  · rw [Database.table_extendColumn_other database column value same] at present
    exact (Database.EveryTable_iff _ _).mp every position table present

/-- For every shaped database, position of a table, column and value function, the database after
{name}`Database.extendColumn` is shaped. Proof sketch: the catalog keeps its length
({name}`Catalog.length_addColumn`) and every entry that is not a table; the row lists keep their
length, and only the table's changes. -/
theorem Database.RowsShaped.extendColumn {database : Database} (shaped : database.RowsShaped) {position : Nat}
    {table : Table} (present : database.table position = some table) (column : CatalogColumn) (value : Row → Value) :
    (database.extendColumn position column value).RowsShaped := by
  rw [Database.RowsShaped_iff] at shaped ⊢
  refine ⟨by simp [Database.extendColumn, Catalog.length_addColumn, shaped.1], fun other absent => ?_⟩
  by_cases equal : other = position
  · subst other
    have kept := Database.table_extendColumn column value present
    simp [Database.table_eq, absent] at kept
  · change (database.catalog.addColumn position column).tableAt other = none at absent
    rw [Catalog.tableAt_addColumn_other _ column equal] at absent
    simpa [Database.extendColumn, List.getD_eq_getElem?_getD, List.getElem?_modify, Ne.symm equal] using
      shaped.2 other absent

/-- Appending a column adds one stored value to each row in its original order.
Proof sketch: reduce the singleton list in the row update. -/
theorem Table.appendColumn_rows (table : Table) (column : CatalogColumn) (value : Value) :
    (table.appendColumns [(column, value)]).rows =
      table.rows.map (·.appendValues [Value.store column.affinity value]) := by rfl

/-- The catalog after ADD COLUMN does not depend on the stored value.
Proof sketch: project the catalog field of the updated database. -/
theorem Database.addColumn_catalog (database : Database) (position : Nat) (column : CatalogColumn)
    (value : Value) : (database.addColumn position column value).catalog =
      database.catalog.addColumn position column := by rfl

/-- Appending one value extends the stored shape by its column.
Proof sketch: compute the singleton column list. -/
theorem Table.appendColumns_shape_single (table : Table) (column : CatalogColumn) (value : Value) :
    (table.appendColumns [(column, value)]).shape =
      { table.shape with columns := table.shape.columns ++ [column] } := by rfl

/-- The condition of ADD COLUMN for "types fit", for the given column: if the target holds a table
with rows, the stored default of the column fits its strict type ({name}`strictDefaultFits`).
Without it a STRICT table gets a cell of the wrong type. A resolver fact: the resolver refuses such
a column ({lit}`add-column-strict-type`). -/
def Database.StrictDefaultFitsAt (database : Database) (target : Nat) (column : CatalogColumn) : Prop :=
  ∀ table, database.table target = some table → table.rows ≠ [] → strictDefaultFits column = true

/-- The source and constraints of a successful column extension. No cell is required on
an empty table. The source keeps foreign-key obligations specific to the actual new cells. -/
structure AddedCell (table : Table) (column : CatalogColumn) (value : Row → Value) : Prop where
  /-- For each existing row, a generated column must be VIRTUAL and the value must equal
  {name}`LiteralData.generatedValue` of its expression on the old row. For an ordinary column,
  {name}`readDefaultValue` must succeed with that row's value. -/
  source : ∀ row ∈ table.rows, match column.generated with
    | some how => how.stored = false ∧ value row = LiteralData.generatedValue how.expression row.values
    | none => readDefaultValue column = .ok (value row)
  /-- For each existing row, the cell after affinity must be non-NULL if required and
  must fit the declared strict type whenever {name}`strictDefaultFits` holds. Every CHECK
  on the column must pass on the row extended by this cell. -/
  valid : ∀ row ∈ table.rows,
    let stored := Value.store column.affinity (value row)
    (column.notNull = true → stored ≠ .null) ∧
    (strictDefaultFits column = true → column.strictType.all (·.fits stored) = true) ∧
    ∀ check ∈ column.checks, LiteralData.checkHolds (row.appendValues [stored]) check = true

/-- Each row function qualifies on an empty table. Proof sketch: neither premise has a member. -/
theorem AddedCell.empty {table : Table} (empty : table.rows = []) (column : CatalogColumn)
    (value : Row → Value) : AddedCell table column value := by constructor <;> simp [empty]

/-- Every read default of an ordinary column passing NOT NULL and CHECK qualifies as a
constant cell. Proof sketch: affinity preserves the read default and the strict test uses
that same value. -/
theorem AddedCell.constant {table : Table} {column : CatalogColumn} {value : Value}
    (ordinary : column.generated = none)
    (read : readDefaultValue column = .ok value) (required : column.notNull = true → value ≠ .null)
    (checks : ∀ row ∈ table.rows, ∀ check ∈ column.checks,
      LiteralData.checkHolds {row with values := row.values ++ [value]} check = true) :
    AddedCell table column (fun _ => value) := by
  refine ⟨by simp [ordinary, read], ?_⟩
  intro row member
  simp only [readDefaultValue_stored column value read, Row.appendValues_eq]
  exact ⟨required, strictDefaultFits_of_read read, checks row member⟩

/-- For every database, target and column: if the default of the column fits its strict type
({name}`strictDefaultFits`), the database meets {name}`Database.StrictDefaultFitsAt` for the column.
That condition says: if the target holds a table with rows, the default of the column fits its strict
type. It requires nothing when the target holds no table or a table without rows. Proof sketch: the
conclusion of the condition is the assumption, whatever the table and its rows are. -/
theorem Database.strictDefaultFitsAt_of_fits {database : Database} {target : Nat} {column : CatalogColumn}
    (fits : strictDefaultFits column = true) : database.StrictDefaultFitsAt target column :=
  fun _ _ _ => fits

/-- The conditions for the row atom, under the selected mapping, through ADD COLUMN of a column
to a target, where the flag tells that the statement refuses a populated table:
* the rows of the target are wide ({name}`Database.RowsWideAt`);
* the declarations of the target name only its columns ({name}`Database.DeclarationsBelowAt`);
* the target selects its parents below its width ({name}`Database.SelectionBelowAt`);
* each declaration of the column is satisfied by each old row with the added cell appended, for
  each table at the target and each row function meeting {name}`AddedCell` of it, except that a statement
  that refuses a populated table requires this only for a table without rows. A column without
  {lit}`REFERENCES`, a table without rows and a NULL cell meet the last item. -/
structure Database.AddColumnRowsCondition (database : Database) (target : Nat) (column : CatalogColumn)
    (refuses : Bool) : Prop where
  /-- Each row of the target has one cell for each column. -/
  wide : database.RowsWideAt target
  /-- Each declaration of the target names only columns of the target. -/
  declared : database.DeclarationsBelowAt target
  /-- The target selects its parents below its width. -/
  below : database.SelectionBelowAt target
  /-- For every table at the target, every row function for which {name}`AddedCell` holds for the table and
  the column, if the statement refuses a populated table then the table has no rows, every declaration
  of the column and every row of the table: the comparison of the declaration, in the selected mapping
  of the catalog with the column, is satisfied by the row with the added cell appended, in the database
  after ADD COLUMN. It requires nothing without a table at the target, for a cell that ADD COLUMN does
  not add, for a refusing statement on a table with rows, for a column without declarations and for a
  table without rows. -/
  newKeys : ∀ table value, database.table target = some table → AddedCell table column value →
    (refuses = true → table.rows = []) → ∀ key ∈ column.foreignKeys, ∀ row ∈ table.rows,
      ((database.catalog.addColumn target column).foreignKeyMapping.link target key).satisfied
        (database.extendColumn target column value) (row.appendValues [Value.store column.affinity (value row)]) = true

/-- For every database, target, column and flag: if the database meets
{name}`Database.AddColumnRowsCondition`, the catalog keeps the selected parent of every old
declaration when ADD COLUMN adds the column ({name}`Catalog.AddColumnKeepsSelection`). Proof sketch:
{name}`Catalog.parentLink_addColumn` for the selection of the target. -/
theorem Database.AddColumnRowsCondition.keepsSelection {database : Database} {target : Nat} {column : CatalogColumn}
    {refuses : Bool} (condition : database.AddColumnRowsCondition target column refuses) :
    database.catalog.AddColumnKeepsSelection target column :=
  Catalog.AddColumnKeepsSelection.of_below column condition.below

/-- For every row with at least the width cells, appended cells, and key term that reads only
columns below the width: the term has the same value ({name}`LiteralData.termValue`) on the row
with the cells appended. Proof sketch: a column below the width is a cell of the row, and an
expression is {name}`Resolved.Expr.eval_append`. -/
theorem LiteralData.termValue_append {width : Nat} {row : Row} (wide : width ≤ row.values.length) (extra : List Value)
    {term : KeyTerm} (below : term.readsBelow width = true) :
    termValue (row.appendValues extra) term = termValue row term := by
  cases term with
  | column position =>
    simp only [KeyTerm.readsBelow_eq, decide_eq_true_eq] at below
    simp [termValue_eq, Row.appendValues_eq, List.getElem?_append_left (Nat.lt_of_lt_of_le below wide)]
  | expression value =>
    simp only [KeyTerm.readsBelow_eq] at below
    simp only [termValue_eq, Row.appendValues_eq,
      Resolved.Expr.eval_append _ (Resolved.EvalContext.plain_rowFree 0) row.values extra wide below]

/-- For every two rows with at least the width cells, cells appended to each of them (the same or other
cells), and unique key that reads only columns below the width: the rows with the cells appended conflict
on the key ({name}`LiteralData.keyEqual`) exactly when the rows do. Proof sketch: the filter
({name}`Resolved.Expr.eval_append`) and each term ({name}`LiteralData.termValue_append`) have
the same value on both rows. -/
theorem LiteralData.keyEqual_append {width : Nat} {first second : Row} (firstWide : width ≤ first.values.length)
    (secondWide : width ≤ second.values.length) (firstExtra secondExtra : List Value) {key : UniqueKey}
    (below : key.readsBelow width = true) :
    keyEqual key (first.appendValues firstExtra) (second.appendValues secondExtra) = keyEqual key first second := by
  simp only [UniqueKey.readsBelow_eq, Bool.and_eq_true, List.all_eq_true] at below
  have applies : ∀ (row : Row) (extra : List Value), width ≤ row.values.length →
      keyApplies key (row.appendValues extra) = keyApplies key row := by
    intro row extra wide
    rw [keyApplies_eq, keyApplies_eq]
    cases filter : key.filter with
    | none => rfl
    | some condition =>
      have reads : condition.readsBelow width = true := by simpa [filter] using below.2
      simp only [Row.appendValues_eq, Resolved.Expr.eval_append _ (Resolved.EvalContext.plain_rowFree 0) row.values extra wide reads]
  unfold keyEqual
  rw [applies first firstExtra firstWide, applies second secondExtra secondWide]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  exact forall_congr' fun term => imp_congr_right fun member => by
    rw [termValue_append firstWide firstExtra (below.1 term member),
      termValue_append secondWide secondExtra (below.1 term member)]

/-- For every database, position, column and value: if the database satisfies
{name}`Database.KeysUnique` and meets the condition of ADD COLUMN at the position
({name}`Database.AddColumnCondition`, which requires nothing when the position holds no table),
the database after {name}`Database.extendColumn` satisfies
{name}`Database.KeysUnique`. Proof sketch: the keys of every position stay the same
({name}`Catalog.uniqueKeys_addColumn`, {name}`Catalog.uniqueKeys_appendColumn`); the table of
the position gets one cell in each row, which changes no conflict on its keys
({name}`LiteralData.keyEqual_append`), and every other table stays. A position without a table
has no table after ADD COLUMN. -/
theorem Database.KeysUnique.addColumn {database : Database} (unique : database.KeysUnique) {target : Nat}
    (condition : database.AddColumnCondition target) (column : CatalogColumn) (value : Row → Value) :
    (database.extendColumn target column value).KeysUnique := by
  apply (Database.EveryTable_iff _ _).mpr
  have keptAt := (Database.EveryTable_iff _ _).mp unique
  intro position table present
  by_cases same : position = target
  · subst same
    cases found : database.table position with
    | none =>
      exfalso
      have absent : database.catalog.tableAt position = none := by simpa [Database.table_eq] using found
      have still := Catalog.tableAt_addColumn_none column absent
      simp [Database.table_eq, Database.extendColumn, still] at present
    | some old =>
      rw [Database.table_extendColumn column value found, Option.some.injEq] at present
      subst present
      obtain ⟨wide, below⟩ := condition.at_table found
      have keys := Catalog.uniqueKeys_appendColumn database.catalog position old.shape column below
      simp only [Table.extendColumns, List.map_cons, List.map_nil, Database.extendColumn, Catalog.uniqueKeys_addColumn, keys]
      intro key member
      rw [List.pairwise_map]
      refine (keptAt position old found key member).imp_of_mem fun {first second} atFirst atSecond distinct => ?_
      rw [LiteralData.keyEqual_append (Nat.le_of_eq (wide.length_eq atFirst).symm) (Nat.le_of_eq (wide.length_eq atSecond).symm)
        _ _ (below key member)]
      exact distinct
  · rw [Database.table_extendColumn_other database column value same] at present
    have kept := keptAt position table present
    simp only [Database.extendColumn, Catalog.uniqueKeys_addColumn]
    exact kept

/-- For every database, supplied mappings and an ADD COLUMN at a target that holds a table: if the
database has compatible parent schemas under the first mapping, the second mapping agrees with it
on every old declaration, the catalog with the column selects the same parent link for every old
declaration, and every declaration of the column has a located parent in the second mapping equal to
the selection of the catalog with the column, the database after {name}`Database.extendColumn` has
compatible parent schemas under the second mapping. Stored rows are not read. The last premise
is empty for a column without {lit}`REFERENCES`. Proof sketch: an old declaration keeps its
located mapping and its selection; a new declaration is the last premise. -/
theorem Database.ParentSchemasCompatible.addColumn {database : Database} {mapping nextMapping : ForeignKeyMapping}
    (holds : database.ParentSchemasCompatible mapping) {target : Nat} {table : Table}
    (found : database.table target = some table) (column : CatalogColumn) (value : Row → Value)
    (same : ∀ position oldTable, database.table position = some oldTable →
      ∀ key ∈ oldTable.shape.allForeignKeys, nextMapping.parent position key = mapping.parent position key)
    (selection : ∀ position oldTable, database.table position = some oldTable →
      ∀ key ∈ oldTable.shape.allForeignKeys,
        (database.catalog.addColumn target column).parentLink key = database.catalog.parentLink key)
    (newKeys : ∀ key ∈ column.foreignKeys,
      (nextMapping.parent target key).isLocated = true ∧
        nextMapping.parent target key = (database.catalog.addColumn target column).parentLink key) :
    (database.extendColumn target column value).ParentSchemasCompatible nextMapping := by
  simp only [Database.ParentSchemasCompatible_iff, Table.ParentSchemasCompatible_iff] at holds ⊢
  intro position grown present key declared
  have unchanged : ∀ oldTable, database.table position = some oldTable → key ∈ oldTable.shape.allForeignKeys →
      (nextMapping.parent position key).isLocated = true ∧
        nextMapping.parent position key = (database.catalog.addColumn target column).parentLink key := by
    intro oldTable oldFound oldDeclared
    rw [same position oldTable oldFound key oldDeclared, selection position oldTable oldFound key oldDeclared]
    exact holds position oldTable oldFound key oldDeclared
  by_cases here : position = target
  · subst here
    rw [Database.table_extendColumn column value found, Option.some.injEq] at present
    subst present
    rcases (CatalogTable.mem_allForeignKeys_appendColumn table.shape column key).mp declared with oldDeclared | fresh
    · exact unchanged table found oldDeclared
    · exact newKeys key fresh
  · rw [Database.table_extendColumn_other database column value here] at present
    exact unchanged grown present declared

/-! Constant-value extension is a structural projection fact, independent of observation contracts. -/

/-- Retain rowids and row order, replacing each row's cells with one observed
supplied value. Use {lean}`Value.null` for a nullable field without a default.
The input cells do not affect the result; an empty input gives an empty output. -/
def constantExtension (value : Value) (rows : List (Int × List (Option Value))) : List (Int × List (Option Value)) :=
  rows.map fun row => (row.1, [some value])

/-- For every table, column, value and requested old-field list, assume:
* Every stored row has one cell per original column.
* {name}`columnPosition` finds no original column with the added column's name.
Then projecting that name after {name}`Table.appendColumns` equals
{name}`constantExtension` of the original old-field projection, with the
affinity-applied value. Thus every old row contributes its physical rowid and
one observed value. The old-field list has no
membership requirement: only its projection's rowids are used. With no rows, the
width assumption is vacuous and both projections are empty; the fresh-name
assumption remains. The proof unfolds the projections and compares each row:
freshness places the new field after the original columns, and row width makes
its selected cell the appended value. -/
theorem Table.project_newColumn {table : Table} {column : CatalogColumn} (value : Value)
    (width : ∀ row ∈ table.rows, row.values.length = table.shape.columns.length)
    (fresh : columnPosition table.shape.columns column.name = none) :
    (table.appendColumns [(column, value)]).project [column.name] =
      constantExtension (Value.store column.affinity value) (table.project fields) := by
  have found := columnPosition_append_new (column := column) fresh (Identifier.sameName_self _)
  simp only [Table.project_eq, Table.appendColumns, Table.extendColumns, constantExtension, List.map_map]
  apply List.map_congr_left
  intro row member
  simp [found, Row.appendValues_eq, ← width row member]

end Belay.Sqlite.Model
