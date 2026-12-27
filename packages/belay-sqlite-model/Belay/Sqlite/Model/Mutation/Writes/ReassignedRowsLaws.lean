module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import Belay.Sqlite.Model.Query
import Belay.Sqlite.Model.Catalog
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! Separate rowid admission from value admission on a table without
a rowid alias, checks or unique indexes. -/

namespace Belay.Sqlite.Model.LiteralData

/-- For every shape without a rowid alias, every pair of row lists
with the same rowids and a permutation of the payloads, if every
original row passes {name}`rowAdmitted` then every new row passes.
For example, the first two payloads can trade places. An empty list
requires no row checks. A rowid alias gives no guarantee.
Proof sketch: recover one old row to justify the rowid bounds and
another to justify the stored cells and width. -/
theorem rowAdmitted_reassigned {shape : CatalogTable} {xs ys : List Row}
    (free : shape.rowidAlias = none) (keys : ys.map Row.rowid = xs.map Row.rowid)
    (values : (ys.map Row.values).Perm (xs.map Row.values))
    (ok : ∀ r ∈ xs, rowAdmitted shape r = true) : ∀ r ∈ ys, rowAdmitted shape r = true := by
  intro r hr
  have hk : r.rowid ∈ xs.map Row.rowid := keys ▸ List.mem_map_of_mem hr
  have hv := values.mem_iff.mp (List.mem_map_of_mem hr)
  obtain ⟨k, old, rflKey⟩ := List.mem_map.mp hk
  obtain ⟨v, mem, rflValues⟩ := List.mem_map.mp hv
  have bk := ok k old
  have bv := ok v mem
  simp only [rowAdmitted, Bool.and_eq_true, free, Option.all_none, and_true] at bk bv ⊢
  rw [← rflKey, ← rflValues]
  exact ⟨⟨bk.1.1, bv.1.2⟩, bv.2⟩

/-- For every shape without CHECK expressions, if the original table
passes {name}`constraints` with no keys, every reassignment of the
same payloads also passes. Empty tables pass vacuously. A key or
CHECK expression falls outside the claim.
Proof sketch: nullability and strict type checks inspect payloads alone.
Recover each new payload in the old table. -/
theorem constraints_reassigned {shape : CatalogTable} {xs ys : List Row}
    (free : shape.allChecks = []) (values : (ys.map Row.values).Perm (xs.map Row.values))
    (ok : constraints [] ⟨shape, xs⟩ = true) : constraints [] ⟨shape, ys⟩ = true := by
  simp [constraints, notNullRows, typedRows, checkedRows, keysUnique, checksHold_eq,
    free, List.all_eq_true] at ok ⊢
  constructor
  · intro r hr
    obtain ⟨v, mem, eq⟩ := List.mem_map.mp (values.mem_iff.mp (List.mem_map_of_mem hr))
    rw [← eq]
    exact ok.1 _ mem
  · intro r hr
    obtain ⟨v, mem, eq⟩ := List.mem_map.mp (values.mem_iff.mp (List.mem_map_of_mem hr))
    simpa [typesFit, eq] using ok.2 _ mem

end Belay.Sqlite.Model.LiteralData
