module

public import Belay.Sqlite.Model.Mutation.Writes.InsertSelectRows
public import Belay.Sqlite.Model.Mutation.Writes.InsertFitsLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralData
import Belay.Sqlite.Model.Mutation.Writes.AdmittedCellLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Writes.CopyInsertLaws
import Belay.Sqlite.Model.Mutation.Writes.CopyRowLaws

public section

set_option doc.verso true

/-! The catalog conditions under which the rows of a source table fit an empty target
when the copy carries an integer primary key. The conditions apply before the INSERT
executes, so the row theorem is independent of statement triggers and scan order. -/

namespace Belay.Sqlite.Model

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
admitted source rows fits an empty target if its cells meet the STRICT types. The
inserted rows, including their rowids, equal that permutation. The source must
satisfy its NOT NULL constraints. Proof sketch: equal affinities give equal widths
and stored cells. At a required target column, the zipped comparison supplies
the source's NOT NULL guarantee. The alias supplies rowid validity and uniqueness
in every scan order. Apply the row insertion and constraint laws for a copy. -/
theorem InsertFits.copy_compatible (ctx : Resolved.EvalContext) {source target : Table} {keys : List UniqueKey}
    {position : Nat} {rows : List Row} (compatible : source.shape.copyCompatible target.shape keys = true)
    (alias : source.shape.rowidAlias = some position) (empty : target.rows = [])
    (admitted : source.Admitted) (sourceNotNull : source.NotNull) (order : rows.Perm source.rows)
    (typed : ∀ row ∈ source.rows, LiteralData.typesFit target.shape row = true) :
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
  rw [insertSelectRows_copy ctx _ _ (by simpa using wide) (by simpa [Row.Stored_iff] using stored)]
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

end Belay.Sqlite.Model
