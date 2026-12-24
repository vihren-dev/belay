module

public import Belay.Sqlite.Model.Mutation.Writes.AutomaticKeys
public import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import all Belay.Sqlite.Model.Mutation.Writes.AutomaticKeys
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Query.Calm.ReferenceLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every list of rows and mark, the implicit candidate exceeds the
mark and every live rowid. Proof sketch: the left argument of the maximum
exceeds every live rowid by induction over the scan. The right exceeds the mark. -/
theorem LiteralData.automaticId_fresh (rows : List Row) (mark : Int) :
    mark < automaticId rows mark ∧ ∀ row ∈ rows, row.rowid < automaticId rows mark := by
  have bound (rest : List Row) (first : Int) :
      let high := rest.foldl (fun largest row => max largest row.rowid) first
      first ≤ high ∧ ∀ row ∈ rest, row.rowid ≤ high := by
    induction rest generalizing first with
    | nil => simp
    | cons x xs ih =>
      have ⟨le, tail⟩ := ih (max first x.rowid)
      simp only [List.foldl_cons, List.mem_cons]
      refine ⟨Int.le_trans (by omega) le, ?_⟩
      rintro row (rfl | member)
      · exact Int.le_trans (by omega) le
      · exact tail _ member
  unfold automaticId
  constructor
  · omega
  intro row member
  cases rows with
  | nil => simp at member
  | cons first rest =>
    have ⟨le, tail⟩ := bound rest first.rowid
    simp only [nextRowid]
    rcases List.mem_cons.mp member with rfl | found
    · omega
    · have := tail row found
      omega

/-- For any table and values, an absent mark selects the ordinary row proposal.
Proof sketch: reduce the branch for an absent mark. -/
theorem LiteralData.proposal_ordinary (table : Table) (values : List Value) :
    proposal table values none = proposedRow table values := by rfl

/-- Deleting all or some rows of an owner preserves its sequence entry when
the sequence table occupies a different position. Proof sketch: the catalog
and the rows at the sequence position are unchanged. -/
theorem Database.sequenceEntry_after_delete (database : Database) (target position : Nat)
    (shape : CatalogTable) (remaining : List Row)
    (located : database.catalog.findTable Catalog.sequenceName = some (position, shape))
    (distinct : position ≠ target) :
    (database.setRows target remaining).sequenceEntry target = database.sequenceEntry target := by
  simp only [sequenceEntry, Database.setRows_catalog, located, Option.bind_eq_bind,
    Option.bind_some, Database.rowsAt_eq, database.table_setRows_other remaining distinct]

/-- For any mark, deleting every live row leaves the implicit candidate
strictly above that mark. Proof sketch: specialize the allocation bound. -/
theorem LiteralData.automaticId_after_delete (mark : Int) : mark < automaticId [] mark :=
  (automaticId_fresh [] mark).1

/-- The runtime check excludes all child and located parent positions.
Proof sketch: inspect each selected parent. -/
theorem Catalog.outsideLinks_sound {catalog : Catalog} {position : Nat}
    (checked : catalog.outsideLinks position = true) : catalog.ForeignKeyOutside position := by
  intro link member
  unfold Catalog.outsideLinks at checked
  have found := List.all_eq_true.mp checked link member
  simp only [Bool.and_eq_true, bne_iff_ne] at found
  refine ⟨found.1, ?_⟩
  intro parent key located
  simpa [located] using found.2

/-- A property preserved by the row fold and by checked writes outside
foreign keys survives the sequence update. For any optional family,
the fold starts in the slot of the frame and may start with any mark.
Proof sketch: split on the statement form, then on the checked write. A
failed fold passes its stop through unchanged. -/
theorem automaticWork_keeps {images : Option (Schemas Database)} {good : KeyState → Prop} {stopped : KeyStop → Prop}
    {database : Database} {frame : RowFrame} {work : RowWork} {run : KeyState → Except KeyStop KeyState}
    (decline : stopped .undescribed)
    (fold : ∀ mark, ResultHolds good stopped (run { rows := database.rows, mark, slot := frame.slot, images }))
    (store : ∀ (state : KeyState) (position : Nat) (table : Table) (rows : List Row), good state →
      (state.database database.catalog).table position = some table →
      (LiteralData.constraints (database.catalog.uniqueKeys position table.shape) { table with rows } &&
        LiteralData.rowidsDistinct { table with rows }) = true →
      rows.all (LiteralData.rowAdmitted table.shape) = true →
      database.catalog.ForeignKeyOutside position →
      good (state.changeRows position fun _ => rows)) :
    ResultHolds good stopped (automaticWork database frame work run images) := by
  have finish (entry : SequenceEntry) (state : KeyState) (held : good state) :
      ResultHolds good stopped (entry.finish database.catalog state) := by
    unfold SequenceEntry.finish
    dsimp only
    split
    · exact held
    unfold KeyState.writeSequence
    split
    · rename_i table found
      dsimp only
      split
      · rename_i passed
        obtain ⟨checked, outside⟩ := (Bool.and_eq_true _ _).mp passed
        obtain ⟨constraints, admitted⟩ := (Bool.and_eq_true _ _).mp checked
        exact store state _ table _ held found constraints admitted (Catalog.outsideLinks_sound outside)
      · exact decline
    · exact decline
  unfold automaticWork
  dsimp only
  repeat' split
  all_goals first | exact decline | exact fold none | exact ResultHolds.bind (fold _) (finish _)

end Belay.Sqlite.Model
