module

public import Belay.Sqlite.Model.Mutation.Writes.UpdateFailure
public import Belay.Sqlite.Model.Mutation.Writes.LiteralData
import all Belay.Sqlite.Model.Mutation.Writes.ConstraintMessages
import all Belay.Sqlite.Model.Mutation.Writes.UpdateFailure
import Belay.Sqlite.Model.Mutation.Writes.TableFailureLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every catalog, table position and failure: {name}`Catalog.candidates` is not empty. Proof
sketch: by cases on the keyed candidates; an empty list gives the one candidate of the row. -/
theorem Catalog.candidates_ne_nil (catalog : Catalog) (table : Nat) (failure : TableFailure) :
    catalog.candidates table failure ≠ [] := by
  unfold Catalog.candidates; split <;> simp

/-- For every catalog, table position, flag and failure: {name}`Catalog.rowCandidates` is not
empty. Proof sketch: by cases on the failure; keys that are not empty map to a list that is not
empty, and each other case is {name}`Catalog.candidates_ne_nil`. -/
theorem Catalog.rowCandidates_ne_nil (catalog : Catalog) (table : Nat) (exact : Bool) (failure : TableFailure) :
    catalog.rowCandidates table exact failure ≠ [] := by
  cases failure with
  | keys failing =>
    cases failing with
    | nil => exact Catalog.candidates_ne_nil _ _ _
    | cons first rest => cases exact <;> simp [Catalog.rowCandidates, Catalog.candidates_ne_nil]
  | notNull _ | strictType _ _ | check _ | rowid =>
    simp only [Catalog.rowCandidates]; exact Catalog.candidates_ne_nil _ _ _

/-- For every catalog, table position, keys, assigned columns, positions and tables {lit}`before` and {lit}`result`:
if the result fails {name}`LiteralData.constraints` of the keys or
{name}`LiteralData.rowidsDistinct`, then the candidates of {name}`Catalog.updateReport` are not empty. Proof sketch: the list of failures is
not empty ({name}`LiteralData.tableFailuresWith_eq_nil_iff` for the fallback), and each failure has
candidates ({name}`Catalog.rowCandidates_ne_nil`). -/
theorem Catalog.updateReport_ne_nil {catalog : Catalog} {table : Nat} {keys : List UniqueKey}
    {assigned positions : List Nat} {before result : Table}
    (fails : ¬(LiteralData.constraints keys result && LiteralData.rowidsDistinct result) = true) :
    (catalog.updateReport table keys assigned positions before result).candidates ≠ [] := by
  simp only [Catalog.updateReport]
  split
  · rename_i none
    have nonempty : LiteralData.tableFailuresWith (result.shape.updateRunsChecks assigned) keys result ≠ [] :=
      fun empty => fails ((LiteralData.tableFailuresWith_eq_nil_iff _ _ _).mp empty)
    obtain ⟨first, rest, split⟩ := List.exists_cons_of_ne_nil nonempty
    simp only [split, List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (Catalog.rowCandidates_ne_nil _ _ _ _) _
  · rename_i first rest _
    simp only [List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (Catalog.rowCandidates_ne_nil _ _ _ _) _

/-- For every table position and optional failure that is some: the candidates of the failure
({name}`Catalog.candidates`), or none for no failure, are not empty. Proof sketch: the failure is
some, so the candidates are those of {name}`Catalog.candidates_ne_nil`. -/
theorem candidates_getD_ne_nil {catalog : Catalog} {target : Nat} {failure : Option TableFailure}
    (found : failure.isSome) : (failure.map (catalog.candidates target)).getD [] ≠ [] := by
  cases failure with
  | none => simp at found
  | some failure => simpa using Catalog.candidates_ne_nil catalog target failure

end Belay.Sqlite.Model
