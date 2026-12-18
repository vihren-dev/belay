module

public import Belay.Sqlite.Model.Query.Calm.ParentLookup
import all Belay.Sqlite.Model.Query.Calm.ParentLookup

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every parent lookup without a skipped row, finding a parent in a list is exactly
finding it in at least one singleton list. This splits a lookup across a physical deletion.
Proof sketch: both rowid and column lookups use the same list existential. -/
theorem parentFound_any (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink)
    (values : List Value) (rows : List Row) :
    parentFound parent key link values rows none =
      rows.any (fun row => parentFound parent key link values [row] none) := by
  cases key with
  | rowid =>
    simp only [parentFound]
    split <;> simp
  | columns pairs => simp [parentFound]

/-- For every successful parent lookup, removing all rows with the old rowid either leaves
a successful lookup or the old row alone satisfies it. The identity premise says every row
with that rowid equals the old row. Proof sketch: the original witness is kept or removed. -/
theorem parentFound_remove_split (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink)
    (values : List Value) (rows : List Row) (old : Row)
    (identity : ∀ candidate ∈ rows, candidate.rowid = old.rowid → candidate = old)
    (found : parentFound parent key link values rows none = true) :
    parentFound parent key link values (rows.filter (·.rowid != old.rowid)) none = true ∨
      parentFound parent key link values [old] none = true := by
  rw [parentFound_any] at found
  obtain ⟨candidate, member, foundParent⟩ := List.any_eq_true.mp found
  by_cases same : candidate.rowid = old.rowid
  · exact .inr (identity candidate member same ▸ foundParent)
  · apply Or.inl
    rw [parentFound_any]
    exact List.any_eq_true.mpr ⟨candidate, List.mem_filter.mpr ⟨member, by simp [same]⟩, foundParent⟩

end Belay.Sqlite.Model
