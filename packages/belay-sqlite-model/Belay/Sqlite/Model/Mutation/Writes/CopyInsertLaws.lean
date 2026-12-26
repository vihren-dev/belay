module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.WriteReadinessLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.RowwiseLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedCellLaws
import Belay.Sqlite.Model.Mutation.Writes.InsertProductionLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! Copying a table with INSERT from a query (ADR 0017, S6). A rebuild of a table copies the rows of the old
table into a new, empty table with the same columns. The compatibility law requires the source
cells to be normalized for the target. An ordinary INSERT can otherwise convert a stored REAL
to INTEGER. The proof checks the NOT NULL and STRICT constraints separately. -/

namespace Belay.Sqlite.Model

/-- For every table shape with a rowid alias at a position and no generated column, every table of that
shape, and every list of rows that have the integer rowid in the alias cell: the rows of the table after
inserting the cells of the rows, one after the other ({name}`LiteralData.inserted`), are the old rows and the
given rows. In plain words, an INSERT whose cells carry their own rowid in the alias cell gives the same
rows. Proof sketch: induction on the rows; for one row the new rowid is the alias cell, and setting the
alias cell to that integer and computing no generated column leaves the cells. -/
theorem LiteralData.inserted_copy_rows (shape : CatalogTable) (position : Nat)
    (alias : shape.rowidAlias = some position) (plain : ∀ column ∈ shape.columns, column.generated = none) :
    ∀ (source : List Row) (target : Table), target.shape = shape →
      (∀ row ∈ source, row.values[position]? = some (.integer row.rowid)) →
      (LiteralData.inserted target (source.map Row.values)).rows = target.rows ++ source
  | [], target, _, _ => by simp [LiteralData.inserted]
  | row :: rest, target, same, aliased => by
    have cell := aliased row (List.mem_cons_self ..)
    have one : LiteralData.insertRow target row.values =
        { target with rows := target.rows ++ [row] } := by
      have rowid : LiteralData.newRowid target row.values = row.rowid := by
        simp [LiteralData.newRowid, same, alias, cell]
      have cells : LiteralData.newCells target row.values row.rowid = row.values := by
        unfold LiteralData.newCells
        rw [LiteralData.generatedCells_plain _ _ (same ▸ plain)]
        simp only [same, alias]
        obtain ⟨inRange, element⟩ := List.getElem?_eq_some_iff.mp cell
        rw [show Value.integer row.rowid = row.values[position] from element.symm]
        exact List.set_getElem_self inRange
      simp [LiteralData.insertRow, rowid, cells]
    have step : LiteralData.inserted target ((row :: rest).map Row.values) =
        LiteralData.inserted { target with rows := target.rows ++ [row] } (rest.map Row.values) := by
      simp [LiteralData.inserted, one]
    rw [step, LiteralData.inserted_copy_rows shape position alias plain rest { target with rows := target.rows ++ [row] }
      same (fun other member => aliased other (List.mem_cons_of_mem _ member))]
    simp

/-- For every empty table and list of rows that carry their rowid in the alias cell (as in
{name}`LiteralData.inserted_copy_rows`): inserting the cells of the rows gives the table of the same shape that
holds the rows. In plain words, a table that is filled with the cells of rows holds those rows. Proof sketch:
{name}`LiteralData.inserted_shape` and {name}`LiteralData.inserted_copy_rows`. -/
theorem LiteralData.inserted_copy (target : Table) (position : Nat) (source : List Row) (empty : target.rows = [])
    (alias : target.shape.rowidAlias = some position)
    (plain : ∀ column ∈ target.shape.columns, column.generated = none)
    (aliased : ∀ row ∈ source, row.values[position]? = some (.integer row.rowid)) :
    LiteralData.inserted target (source.map Row.values) = ⟨target.shape, source⟩ := by
  have shape := LiteralData.inserted_shape target (source.map Row.values)
  have rows := LiteralData.inserted_copy_rows target.shape position alias plain source target rfl aliased
  rw [empty] at rows
  cases inserted : LiteralData.inserted target (source.map Row.values) with
  | mk shape' rows' =>
    rw [inserted] at shape rows
    simp_all

/-- A pair is in the zip of two lists exactly when its two parts are at one position of the two lists. -/
private theorem mem_zip_iff_position {α β : Type} {first : List α} {second : List β} {a : α} {b : β} :
    (a, b) ∈ first.zip second ↔ ∃ i : Nat, first[i]? = some a ∧ second[i]? = some b := by
  rw [List.mem_iff_getElem?]
  simp [List.getElem?_zip_eq_some]

/-- For every key on the rowid alias cell of a table (one term, the cell at the position, and no filter) and every
list of rows that carry their rowid in that cell and do not repeat a rowid: the rows do not conflict on the key
({name}`LiteralData.uniqueRows`). In plain words, a key on the rowid alias is kept by distinct rowids. Proof
sketch: induction on the rows; two integer cells conflict only when they are equal, and the rowids differ. -/
theorem LiteralData.uniqueRows_alias (key : UniqueKey) (position : Nat)
    (terms : key.terms = [{ term := .column position }]) (filter : key.filter = none) :
    ∀ rows : List Row, (∀ row ∈ rows, row.values[position]? = some (.integer row.rowid)) →
      (rows.map Row.rowid).Nodup → LiteralData.uniqueRows key rows = true
  | [], _, _ => rfl
  | row :: rest, aliased, nodup => by
    rw [List.map_cons, List.nodup_cons] at nodup
    have apart : rest.any (LiteralData.keyEqual key row) = false := by
      rw [List.any_eq_false]
      intro other member
      have different : row.rowid ≠ other.rowid := fun same => nodup.1 (same ▸ List.mem_map_of_mem member)
      have atRow := aliased row (List.mem_cons_self ..)
      have atOther := aliased other (List.mem_cons_of_mem _ member)
      intro equal
      simp only [LiteralData.keyEqual, LiteralData.keyApplies_eq, filter, terms, LiteralData.termValue_eq,
        atRow, atOther, List.all_cons, List.all_nil, LiteralData.keyCellsEqual_iff, Bool.and_true, Bool.true_and] at equal
      exact absurd (Collation.compare_integer_eq _ _ _ (by simpa using equal)) different
    simp only [LiteralData.uniqueRows, apart, Bool.not_false, Bool.true_and]
    exact LiteralData.uniqueRows_alias key position terms filter rest
      (fun other member => aliased other (List.mem_cons_of_mem _ member)) nodup.2

/-- For every empty target table with a rowid alias, without generated column or CHECK constraint, whose only
keys are on the alias, and every list of rows that
* carry their rowid in the alias cell, with a rowid in range and no rowid twice,
* have one cell for each column of the target, in the stored form of the column,
* fit the STRICT types of the target ({name}`LiteralData.typesFit`), which asks nothing of a column without
  a STRICT type,
* and hold no NULL in a NOT NULL column of the target,

the cells of the rows fit the target ({name}`InsertFits`), when the alias of the target is an integer column.
In plain words, copying valid rows into an empty table of the same columns fits, as far as the rows meet what
the new table asks of a cell: its NOT NULL columns and its STRICT types. Proof sketch: the table that the
insert gives holds the rows ({name}`LiteralData.inserted_copy`); each field is the Boolean form of one
premise, over the zipped columns and cells. -/
theorem InsertFits.copy (keys : List UniqueKey) (target : Table) (position : Nat) (source : List Row)
    (empty : target.rows = []) (alias : target.shape.rowidAlias = some position)
    (aliasInteger : LiteralData.aliasReady target.shape = true)
    (plain : ∀ column ∈ target.shape.columns, column.generated = none)
    (typed : ∀ row ∈ source, LiteralData.typesFit target.shape row = true)
    (unchecked : target.shape.allChecks = [])
    (aliasKeys : ∀ key ∈ keys, key.terms = [{ term := .column position }] ∧ key.filter = none)
    (aliased : ∀ row ∈ source, row.values[position]? = some (.integer row.rowid))
    (wide : ∀ row ∈ source, row.values.length = target.shape.columns.length)
    (stored : ∀ row ∈ source, row.Stored target.shape.columns)
    (notNull : ∀ row ∈ source, ∀ (i : Nat) (column : CatalogColumn) (value : Value),
      target.shape.columns[i]? = some column → row.values[i]? = some value → column.notNull = true → value ≠ .null)
    (distinct : (source.map Row.rowid).Nodup) (inRange : ∀ row ∈ source, validRowid row.rowid) :
    InsertFits keys target (source.map Row.values) := by
  have copied := LiteralData.inserted_copy target position source empty alias plain aliased
  refine ⟨?_, aliasInteger, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro values member
    obtain ⟨row, inSource, rfl⟩ := List.mem_map.mp member
    simp [LiteralData.aliasMismatch, alias, aliased row inSource]
  · simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Bool.and_eq_true, beq_iff_eq]
    intro row inSource
    refine ⟨wide row inSource, ?_⟩
    simp only [Prod.forall, mem_zip_iff_position]
    rintro column value ⟨i, atColumn, atValue⟩
    exact (LiteralData.storedForm_iff _ _).mpr ((Row.Stored_iff _ _).mp (stored row inSource) i column value atColumn atValue)
  · rw [copied]
    simp only [LiteralData.notNullRows, List.all_eq_true, Prod.forall, mem_zip_iff_position, Bool.or_eq_true,
      Bool.not_eq_true', bne_iff_ne, ne_eq]
    rintro row inSource column value ⟨i, atColumn, atValue⟩
    by_cases required : column.notNull = true
    · exact Or.inr (notNull row inSource i column value atColumn atValue required)
    · exact Or.inl (by simpa using required)
  · rw [copied]
    simp only [LiteralData.typedRows, List.all_eq_true]
    exact typed
  · rw [copied]
    simp [LiteralData.checkedRows, LiteralData.checksHold_eq, unchecked]
  · rw [copied]
    simp only [LiteralData.keysUnique, List.all_eq_true]
    exact fun key member => LiteralData.uniqueRows_alias key position (aliasKeys key member).1
      (aliasKeys key member).2 source aliased distinct
  · rw [copied]
    rw [Table.rowidsDistinct_iff, Table.rowidsDistinct_iff_nodup]
    exact distinct
  · rw [copied]
    simp only [List.all_eq_true, LiteralData.boundedInteger_iff]
    simpa only [validRowid_iff] using inRange

/-- For every evaluation context, list of target columns and list of input rows, suppose
each row has one cell per column and each cell satisfies {name}`Value.Normalized` for that
column. Then {name}`insertSelectRows` with all source columns in order returns the input rows.
A REAL in a NUMERIC column can be stored without being normalized. Proof sketch: each
position reads its own value and {name}`Value.store` leaves that value unchanged. -/
theorem insertSelectRows_copy (context : Resolved.EvalContext) (columns : List CatalogColumn) (rows : List (List Value))
    (wide : ∀ row ∈ rows, row.length = columns.length)
    (normalized : ∀ row ∈ rows, ∀ (i : Nat) (c : CatalogColumn) (v : Value),
      columns[i]? = some c → row[i]? = some v → Value.Normalized c.affinity v) :
    insertSelectRows context columns ((List.range columns.length).map Resolved.SourceCell.source) rows = rows := by
  unfold insertSelectRows
  conv => rhs; rw [← List.map_id rows]
  apply List.map_congr_left
  intro row member
  apply List.ext_getElem?
  intro position
  have length := wide row member
  by_cases inside : position < columns.length
  · have atRow : row[position]? = some (row.getD position .null) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : position < row.length)]
      rfl
    have atColumn : columns[position]? = some columns[position] := List.getElem?_eq_getElem inside
    have fixed : Value.store columns[position].affinity (row.getD position .null) = row.getD position .null :=
      normalized row member position columns[position] _ atColumn atRow
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_range inside, Option.map_some,
      Nat.zero_add, atColumn, Resolved.SourceCell.valueOver]
    simp only [Option.getD_some, id_eq, fixed]
    exact atRow.symm
  · have outside : row.length ≤ position := by omega
    simp [inside, List.getElem?_eq_none outside]

/-- A transfer that copies rowids directly is unavailable when write programs run.
Proof sketch: the transfer condition requires the absence of write rules. -/
theorem insertSelectTransferRowids_withRules (target : Nat) (cells : List Resolved.SourceCell) (query : Resolved.Query)
    (table : Table) (db : Database) (rules : Resolved.WriteRules) :
    insertSelectTransferRowids target cells query table db (some rules) = none := by
  unfold insertSelectTransferRowids
  split <;> simp

/-- A target with a rowid alias never needs an implicit transfer of rowids.
Proof sketch: a table source fails the alias test and all other sources return no transfer. -/
theorem insertSelectTransferRowids_alias (target : Nat) (cells : List Resolved.SourceCell)
    (query : Resolved.Query) (table : Table) (database : Database) (rules : Option Resolved.WriteRules)
    {position : Nat} (alias : table.shape.rowidAlias = some position) :
    insertSelectTransferRowids target cells query table database rules = none := by
  unfold insertSelectTransferRowids
  split <;> simp [alias]

/-- A nonempty RETURNING list forces source collection.
Proof sketch: the nonempty list sets the collection flag regardless of the other tests. -/
theorem Resolved.Statement.collectsSource_cons (target : Nat) (query : Resolved.Query)
    (subs : List Resolved.Query) (head : Resolved.Expr × String) (tail : List (Resolved.Expr × String))
    (rules : Option Resolved.WriteRules) :
    Resolved.Statement.collectsSource target query subs (head :: tail) rules = true := by
  simp [Resolved.Statement.collectsSource]

/-! The catalog conditions under which the rows of a source table fit an empty target
when the copy carries an integer primary key. The conditions apply before the INSERT
executes, so the row theorem is independent of statement triggers and scan order. -/

/-- For two definitions and the target's unique keys, check width, storage affinities,
rowid alias and the constraints that copying can discharge from the schema. Every
target NOT NULL must already be required in the source. The caller supplies the
remaining STRICT typing premise for the actual rows. -/
def CatalogTable.copyCompatible (source target : CatalogTable) (keys : List UniqueKey) : Bool :=
  target.columns.map CatalogColumn.affinity == source.columns.map CatalogColumn.affinity &&
  (source.columns.zip target.columns).all (fun (old, new) => !new.notNull || old.notNull) &&
  source.rowidAlias == target.rowidAlias && LiteralData.aliasReady target &&
  target.columns.all (·.generated.isNone) && target.allChecks.isEmpty &&
  keys.all (fun key => target.rowidAlias.any (fun pos => key.terms == [{ term := .column pos }] && key.filter.isNone))

/-- For compatible definitions and a shared rowid alias, every permutation of the
admitted source rows fits an empty target if its cells meet the STRICT types and
satisfy {name}`Value.Normalized` for their target columns. The inserted rows, including
their rowids, equal that permutation. The source must satisfy its NOT NULL constraints.
Proof sketch: equal affinities give equal widths and stored cells. Normalization
preserves the exact representation of each cell during {name}`insertSelectRows`.
At a required target column the zipped comparison supplies the source's NOT NULL guarantee. The alias supplies rowid validity and uniqueness
in every scan order. Apply the row insertion and constraint laws for a copy. -/
theorem InsertFits.copy_compatible (ctx : Resolved.EvalContext) {source target : Table} {keys : List UniqueKey}
    {position : Nat} {rows : List Row} (compatible : source.shape.copyCompatible target.shape keys = true)
    (alias : source.shape.rowidAlias = some position) (empty : target.rows = [])
    (admitted : source.Admitted) (sourceNotNull : source.NotNull) (order : rows.Perm source.rows)
    (typed : ∀ row ∈ source.rows, LiteralData.typesFit target.shape row = true)
    (normalized : ∀ row ∈ source.rows, ∀ (i : Nat) (c : CatalogColumn) (v : Value),
      target.shape.columns[i]? = some c → row.values[i]? = some v → Value.Normalized c.affinity v) :
    let values := insertSelectRows ctx target.shape.columns ((List.range target.shape.columns.length).map .source)
      (rows.map Row.values)
    InsertFits keys target values ∧ (LiteralData.inserted target values).rows = rows := by
  dsimp only
  simp only [CatalogTable.copyCompatible, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, List.isEmpty_iff] at compatible
  obtain ⟨⟨⟨⟨⟨⟨affinities, required⟩, sameAlias⟩, ready⟩, plain⟩, noChecks⟩, onlyKey⟩ := compatible
  have targetAlias := sameAlias.symm.trans alias
  have width : target.shape.columns.length = source.shape.columns.length := by
    simpa using congrArg List.length affinities
  have aliased : ∀ row ∈ rows, row.values[position]? = some (.integer row.rowid) :=
    fun row member => (Row.Aliased_iff _ _).mp
      ((Table.RowsAliased_iff_forall _).mp admitted.rowsAliased row (order.mem_iff.mp member)) position alias
  have wide : ∀ row ∈ rows, row.values.length = target.shape.columns.length :=
    fun row m => (admitted.rowsWide.length_eq (order.mem_iff.mp m)).trans width.symm
  have stored : ∀ row ∈ rows, row.Stored target.shape.columns :=
    fun row m => Row.Stored.of_affinities affinities ((Table.RowsStored_iff_forall _).mp admitted.rowsStored row (order.mem_iff.mp m))
  have fixed : ∀ values ∈ rows.map Row.values, ∀ (i : Nat) (c : CatalogColumn) (v : Value),
      target.shape.columns[i]? = some c → values[i]? = some v → Value.Normalized c.affinity v := by
    intro values member
    obtain ⟨row, inRows, rfl⟩ := List.mem_map.mp member
    exact normalized row (order.mem_iff.mp inRows)
  rw [insertSelectRows_copy ctx _ _ (by simpa using wide) fixed]
  refine ⟨InsertFits.copy keys target position rows empty targetAlias ready plain
    (fun row m => typed row (order.mem_iff.mp m)) noChecks ?_ aliased wide stored ?_
    ((order.map Row.rowid).nodup_iff.mpr ((Table.rowidsDistinct_iff_nodup _).mp admitted.rowidsDistinct))
    (fun row m => (Table.rowidsInRange_iff_forall _).mp admitted.rowidsInRange row (order.mem_iff.mp m)),
    congrArg Table.rows (LiteralData.inserted_copy target position rows empty targetAlias plain aliased)⟩
  · intro key m
    simpa [targetAlias] using onlyKey key m
  · intro row m i new value atNew atValue needed
    have inside := (List.getElem?_eq_some_iff.mp atNew).1
    have oldInside : i < source.shape.columns.length := width ▸ inside
    have atOld := List.getElem?_eq_getElem oldInside
    have pair : (source.shape.columns.zip target.shape.columns)[i]? = some (source.shape.columns[i], new) :=
      List.getElem?_zip_eq_some.mpr ⟨atOld, atNew⟩
    have prior := required _ (List.mem_iff_getElem?.mpr ⟨i, pair⟩)
    exact (Table.NotNull_iff_forall _).mp sourceNotNull row (order.mem_iff.mp m) i _ value atOld atValue (by simpa [needed] using prior)

/-- Appending the next rowid increases the next allocation by one. -/
private theorem nextRowid_append_next (rows : List Row) (values : List Value) :
    LiteralData.nextRowid (rows ++ [⟨LiteralData.nextRowid rows, values⟩]) = LiteralData.nextRowid rows + 1 := by
  cases rows with
  | nil => rfl
  | cons head tail =>
    simp [LiteralData.nextRowid, List.foldl_append]
    apply Int.max_eq_right
    omega

/-- Without an alias or generated columns, insertion appends each input row with consecutive rowids
starting at the specified natural number when it is the next rowid of the table.
Proof sketch: each insertion leaves the cells intact and increases the next rowid by one. -/
private theorem LiteralData.inserted_implicit_from (table : Table) (values : List (List Value)) (first : Nat)
    (alias : table.shape.rowidAlias = none) (plain : ∀ column ∈ table.shape.columns, column.generated = none)
    (start : nextRowid table.rows = first) :
    (inserted table values).rows = table.rows ++ (values.zipIdx first).map (fun (cells, id) => ⟨id, cells⟩) := by
  induction values generalizing table first with
  | nil => simp [inserted]
  | cons cells rest ih =>
    have add : insertRow table cells = { table with rows := table.rows ++ [⟨first, cells⟩] } := by
      simp [insertRow, newRowid, newCells, alias, generatedCells_plain _ _ plain, start]
    change (inserted (insertRow table cells) rest).rows = _
    rw [add]
    have next : nextRowid (table.rows ++ [⟨first, cells⟩]) = ((first + 1 : Nat) : Int) := by
      rw [← start, nextRowid_append_next, start]
      simp
    rw [ih { table with rows := table.rows ++ [⟨first, cells⟩] } (first + 1) alias plain next]
    simp [List.zipIdx_cons, List.append_assoc]

/-- For every empty table without a rowid alias or generated columns and every list of cell
lists, {name}`LiteralData.inserted` gives exactly those cells in input order, with rowids
1, 2, and so on. This describes the row operation even when a statement constraint would
reject the input. Proof sketch: the next rowid of an empty table is 1, and each insertion
advances it by one. -/
theorem LiteralData.inserted_copy_implicit (target : Table) (values : List (List Value))
    (empty : target.rows = []) (alias : target.shape.rowidAlias = none)
    (plain : ∀ column ∈ target.shape.columns, column.generated = none) :
    (inserted target values).rows = (values.zipIdx 1).map (fun (cells, id) => ⟨id, cells⟩) := by
  simpa [empty] using inserted_implicit_from target values 1 alias plain (by rw [empty]; rfl)

/-- A compatible target has the source rowid alias.
Proof sketch: project the alias test from the compatibility check. -/
theorem CatalogTable.copyCompatible_alias {source target : CatalogTable} {keys : List UniqueKey}
    (compatible : source.copyCompatible target keys = true) : target.rowidAlias = source.rowidAlias := by
  simp only [CatalogTable.copyCompatible, Bool.and_eq_true, beq_iff_eq] at compatible
  exact compatible.1.1.1.1.2.symm

/-! A query that copies every source column yields the source cells, in each
order in which the database can scan the source table. -/

/-- A plain resolved SELECT of all columns of one table in their original order.
The caller supplies SQLite's result column names. -/
def Resolved.Query.copyOf (position width : Nat) (names : List String) : Resolved.Query :=
  .simple [.first position] none ((List.range width).map fun i => .scalar (.column i)) names

/-- For every source table satisfying {name}`Table.Admitted` at the given position in the
database, every list of result names, context with faultless and certain subquery runs and
either value of the streaming flag, take the query {name}`Resolved.Query.copyOf` at that
position with width equal to the number of columns of the source table. It selects every
source column in order. Each order in {name}`Table.accessOrders` gives one production
whose rows are that scan’s cell values and whose failure field is {lean}`(none : Option SourceFailure)`.
The result is exactly this list in scan order with only the first occurrence of each production. Proof sketch:
a simple projection contains no fallible calls. Each scan permutes the rows,
so its cells have the source width and projecting all its columns is identity. -/
theorem Resolved.Query.productions_copyOf (context : Resolved.EvalContext) (database : Database) (position : Nat)
    (table : Table) (names : List String) (streaming : Bool) (quiet : context.Quiet)
    (certain : context.Certain)
    (present : database.table position = some table) (admitted : table.Admitted) :
    (copyOf position table.shape.columns.length names).productions context database streaming =
      some (((Table.accessOrders database.catalog position table).map fun order =>
        ({ rows := order.map Row.values, failure := none } : SourceProduction)).eraseDups) := by
  let query := copyOf position table.shape.columns.length names
  have plain : query.expressions.all (!·.any Resolved.Expr.isFallibleCall) = true := by
    have mapped := List.map_map (l := List.range table.shape.columns.length)
      (f := Resolved.Expr.column) (g := Resolved.Output.scalar)
    unfold query copyOf
    simp only [Function.comp_def] at mapped
    rw [← mapped]
    rw [Resolved.Query.simple_scalar_expressions]
    simp [Resolved.QuerySource.first_expressions, List.all_eq_true]
    intro i _
    rw [Resolved.Expr.any_step]
    simp [Resolved.Expr.isFallibleCall_step]
  have shape := Resolved.Query.simple_eq [.first position] none
    ((List.range table.shape.columns.length).map fun i => .scalar (.column i)) names
  unfold query at plain
  unfold copyOf at plain ⊢
  rw [shape] at plain ⊢
  rw [Resolved.Query.productions_scan context _ database position table streaming rfl rfl rfl rfl rfl rfl rfl rfl
    plain quiet certain present (by rw [Resolved.Query.hasOrCondition_of_filter_none _ rfl]; rfl)]
  congr 2
  apply List.map_congr_left
  intro order member
  have perm := Table.accessOrders_perm database.catalog position table
    ((Table.rowidsDistinct_iff_nodup table).mp admitted.rowidsDistinct) order member
  have wide : ∀ cells ∈ order.map Row.values, cells.length = table.shape.columns.length := by
    simpa using fun row m => admitted.rowsWide.length_eq (perm.mem_iff.mp m)
  rw [Resolved.Query.results_copy rfl rfl rfl rfl rfl rfl context _ rfl rfl _ wide]

/-- Copying a table reads each source column in order. Proof sketch: specialize
the scalar projection formula to the column positions of the copy. -/
theorem Resolved.Query.copyOf_expressions (position width : Nat) (names : List String) :
    (Resolved.Query.copyOf position width names).expressions = (List.range width).map Resolved.Expr.column := by
  have h := Resolved.Query.simple_scalar_expressions [.first position] none
    ((List.range width).map Resolved.Expr.column) names
  simpa [Resolved.Query.copyOf, List.map_map, Function.comp_def, Resolved.QuerySource.first_expressions] using h

end Belay.Sqlite.Model
