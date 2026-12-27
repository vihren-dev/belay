module

import Belay.Sqlite.Model.Bags
public import Belay.Sqlite.Model.Execution.Dispatch.FreeCopyLaws
public import Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
import Belay.Sqlite.Model.Catalog
import Belay.Sqlite.Model.Mutation
import all Belay.Sqlite.Model.Execution.Dispatch.Materialize
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Relate the row assignment for an unordered CTAS to its ordinary effects. -/

namespace Belay.Sqlite.Model

/-- All orders assign the same sequence of rowids to a fixed number
of input rows. Proof sketch: each rowid is its position plus one. -/
private theorem materialized_keys (cols : List CatalogColumn) (flex : List Bool)
    {xs ys : List (List Value)} (len : ys.length = xs.length) :
    (materializedRows cols flex ys).map Row.rowid = (materializedRows cols flex xs).map Row.rowid := by
  apply List.ext_getElem
  · simp [materializedRows_eq, len]
  · intros; simp [materializedRows_eq]

/-- Storage conversion follows the permutation of the source payloads. -/
private theorem materialized_payloads (cols : List CatalogColumn) (flex : List Bool)
    {xs ys : List (List Value)} (perm : ys.Perm xs) :
    ((materializedRows cols flex ys).map Row.values).Perm
      ((materializedRows cols flex xs).map Row.values) := by
  have vs (rows) : (materializedRows cols flex rows).map Row.values =
      rows.map (materializedValues cols flex) := by
    apply List.ext_getElem
    · simp [materializedRows_eq]
    · intros; simp [materializedRows_eq]
  rw [vs, vs]
  exact perm.map _

variable {database db : Database} {target : Nat} {name : Identifier} {shape : CatalogTable}
  {flex : List Bool} {sample : SourceProduction}

/-- For any successful copy into a new table with no unique keys, any
permutation of the same production rows ending normally succeeds.
Its database is the created table populated by {name}`materializedRows`
on that order. For example, exchanging the rows exchanges the payloads
at their assigned rowids. A failed sample or additional key gives no
guarantee.
Proof sketch: creation checks the plain table shape. Reordering
preserves the assigned rowid sequence and permutes the stored payloads.
The checks on a shape without a rowid alias, CHECK or unique key
therefore still pass. -/
theorem materializeEffect_perm
    (free : (database.createTableWithSequence name shape).keys target ⟨shape, []⟩ = [])
    (success : materializeEffect database target name shape flex sample = .ok db)
    {rows : List (List Value)} (perm : rows.Perm sample.rows) :
    materializeEffect database target name shape flex ⟨rows, none⟩ =
      .ok ((database.createTableWithSequence name shape).setRows target
        (materializedRows shape.columns flex rows)) := by
  let before := materializedRows shape.columns flex sample.rows
  let after := materializedRows shape.columns flex rows
  have keys := materialized_keys shape.columns flex perm.length_eq
  have values := materialized_payloads shape.columns flex perm
  unfold materializeEffect at success ⊢
  split at success
  · contradiction
  dsimp only at success ⊢
  split at success
  · rename_i checks
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, free] at checks
    obtain ⟨⟨⟨⟨⟨⟨⟨pos, aligned⟩, plain⟩, flags⟩, widths⟩, empty⟩, con, distinct⟩, ok⟩ := checks
    have alias : shape.rowidAlias = none := by rw [plain]
    have noCheck : shape.allChecks = [] := by
      rw [plain, CatalogTable.allChecks_eq]
      simp
    have valid := LiteralData.rowAdmitted_reassigned alias keys values ok
    have legal := LiteralData.constraints_reassigned noCheck values con
    have fresh : LiteralData.rowidsDistinct ⟨shape, after⟩ = true := by
      rw [Table.rowidsDistinct_iff, Table.rowidsDistinct_iff_nodup] at distinct ⊢
      exact keys.symm ▸ distinct
    refine ite_eq_left ?_
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, free]
    exact ⟨⟨⟨⟨⟨⟨⟨pos, aligned⟩, plain⟩, flags⟩, fun row h => widths row (perm.mem_iff.mp h)⟩,
      empty⟩, legal, fresh⟩, valid⟩
  · contradiction

/-- For every list of input rows, columns and conversion flags, the
witness of the fresh assignment starting at one on the converted rows
is exactly {name}`materializedRows`, including order and physical keys.
An empty input produces an empty witness.
Proof sketch: the sample entries have strictly increasing keys, so
sorting preserves them. All keys are positive, so conversion through
natural numbers recovers the original integers. -/
theorem materialized_witness (columns : List CatalogColumn) (flex : List Bool)
    (rows : List (List Value)) :
    RowAssignment.witness (Bags.Assignment.fresh 1 (rows.map (materializedValues columns flex))) =
      materializedRows columns flex rows := by
  let entries := (List.range' 1 rows.length).zip (rows.map (materializedValues columns flex))
  have sorted : entries.Pairwise (fun a b => decide (a.1 ≤ b.1) = true) := by
    have lt : entries.Pairwise (fun a b => a.1 < b.1) := by
      apply (List.pairwise_map (R := fun x y : Nat => x < y) (f := Prod.fst)).mp
      unfold entries
      rw [List.map_fst_zip (by simp)]
      exact List.pairwise_lt_range'
    exact lt.imp fun {_ _} h => by simp [Nat.le_of_lt h]
  simp only [RowAssignment.witness, Bags.Assignment.sample, Bags.Assignment.fresh,
    List.length_map, List.nil_append]
  rw [List.mergeSort_of_pairwise sorted]
  unfold entries
  rw [← materialized_entries]
  simp only [List.map_map, Function.comp_def, materializedRows_eq]
  apply List.ext_getElem
  · simp
  · intros; simp; omega

/-- For every source, conversion and physical row list, the list is a
witness of some permutation of the fresh assignment's pool exactly
when it is the ordinary materialization of a source permutation.
For example, equal converted values can come from distinct source rows.
Proof sketch: lift the pool permutation through the conversion. Equal
lengths preserve the slots, then {name}`materialized_witness` identifies
the concrete rows. In reverse, map conversion over the permutation. -/
theorem materialized_witness_iff (cols : List CatalogColumn) (flex : List Bool)
    (source : List (List Value)) (rows : List Row) :
    let group := Bags.Assignment.fresh 1 (source.map (materializedValues cols flex))
    (∃ values, values.Perm group.pool ∧ rows = RowAssignment.witness { group with pool := values }) ↔
      ∃ order, order.Perm source ∧ rows = materializedRows cols flex order := by
  intro group
  have eq (order : List (List Value)) (perm : order.Perm source) :
      RowAssignment.witness { group with pool := order.map (materializedValues cols flex) } =
        materializedRows cols flex order := by
    rw [← materialized_witness]
    simp only [group, Bags.Assignment.fresh, List.length_map, perm.length_eq]
  constructor
  · rintro ⟨values, valid, rfl⟩
    obtain ⟨order, perm, rfl⟩ := Bags.Bag.exists_perm_of_perm_map (materializedValues cols flex)
      (l := source) valid.symm
    exact ⟨order, perm, eq order perm⟩
  · rintro ⟨order, perm, rfl⟩
    exact ⟨_, perm.map (materializedValues cols flex), (eq order perm).symm⟩

end Belay.Sqlite.Model
