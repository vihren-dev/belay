module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The catalog change of DROP INDEX and DROP TABLE (ADR 0014, D7): the objects at some
positions leave the catalog, and the later objects move to lower positions. Resolution and
execution both use {lit}`Catalog.drop`, so they give the same catalog (ADR 0013). -/

namespace Belay.Sqlite.Model

/-- The positions that DROP TABLE removes for the table at the position: the table, then
each index and each trigger on it in catalog order; a trigger names its table by name. -/
def Catalog.tableObjects (catalog : Catalog) (position : Nat) : List Nat :=
  let name := (catalog[position]?).map (·.name)
  position :: catalog.zipIdx.filterMap fun (object, place) => match object.entry with
    | .index found => if found.table == position then some place else none
    | .trigger found => if name.any found.table.sameName then some place else none
    | .table _ | .view _ => none

end Belay.Sqlite.Model
