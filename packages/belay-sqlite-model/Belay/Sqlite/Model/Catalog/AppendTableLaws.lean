module

public import Belay.Sqlite.Model.Catalog.DatabaseData
import all Belay.Sqlite.Model.Catalog.DatabaseData

public section

set_option doc.verso true

/-! Position lookups in a catalog extended with tables and indexes. -/

namespace Belay.Sqlite.Model

/-- For every pair of databases, appending the second catalog and
row store leaves {name}`Database.table` unchanged at all positions in
the first catalog if its rows and catalog have the same length.
Outside these bounds or without alignment there is no conclusion.
Proof sketch: both lookups fall in the left list. -/
theorem Database.table_append_base (base extra : Database)
    (aligned : base.rows.length = base.catalog.length) {i : Nat} (small : i < base.catalog.length) :
    (Database.mk (base.catalog ++ extra.catalog) (base.rows ++ extra.rows)).table i =
      base.table i := by
  have within : i < base.rows.length := aligned.symm ▸ small
  simp only [Database.table, Catalog.tableAt, List.getD_eq_getElem?_getD,
    List.getElem?_append_left small, List.getElem?_append_left within]

/-- Each mapped element keeps its relative position between any two lists. -/
private theorem extra_index {A B} (base : List A) {xs : List B} (f : B → A)
    (rest : List A) {x : B} {i : Nat} (hit : xs[i]? = some x) :
    (base ++ xs.map f ++ rest)[base.length + i]? = some (f x) := by
  have bound : i < xs.length := (List.getElem?_eq_some_iff.mp hit).1
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
    List.getElem?_append_left (show i < (xs.map f).length from by simpa using bound),
    List.getElem?_map, hit]
  rfl

/-- For every base with equally long catalog and row store, list of named
tables and trailing catalog, append {name}`Database.ofTables` followed by
that catalog with empty row lists. For any table at a position in the
list, {name}`Database.table` at that position offset by the base catalog
length returns the table. No claim is made for absent positions or
unequal lengths. Proof sketch: look up the shape and rows at the same
offset in the two mapped lists. -/
theorem Database.table_append_operand (base : Database) (tables : List (Identifier × Table))
    (ix : Catalog) (aligned : base.rows.length = base.catalog.length) (i : Nat)
    {t : Identifier × Table} (hit : tables[i]? = some t) :
    (Database.mk (base.catalog ++ (Database.ofTables tables).catalog ++ ix)
      (base.rows ++ (Database.ofTables tables).rows ++ List.replicate ix.length [])).table
      (base.catalog.length + i) = some t.2 := by
  obtain ⟨name, shape, rows⟩ := t
  simp only [Database.table, Catalog.tableAt, Database.ofTables, List.getD_eq_getElem?_getD]
  rw [extra_index _ _ _ hit, ←aligned, extra_index _ _ _ hit]
  rfl

section

/-- For every list of named tables, the catalog of {name}`Database.ofTables`
has exactly the corresponding names and table shapes, in input order.
Proof sketch: project the catalog before collecting the row stores. -/
theorem Database.ofTables_catalog (tables : List (Identifier × Table)) :
    (Database.ofTables tables).catalog =
      tables.map (fun x => CatalogObject.mk x.1 (.table x.2.shape)) := by rfl

end
end Belay.Sqlite.Model
