module

public import Belay.Sqlite.Model.Query.Calm.PragmaRun
public import Belay.Sqlite.Model.Query.Calm.TableBlocksLaws
import Belay.Sqlite.Model.Query.Calm.ForeignKeyCheckLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyCheckContinuesLaws

public section

set_option doc.verso true

/-! Bound the number of foreign-key result blocks using the catalog, for schema-only success. -/

namespace Belay.Sqlite.Model

/-- The unqualified foreign-key check has a modeled row order for every choice of
rows when at most one checked table has a child link. Checking a named table
inspects only that position. -/
def Catalog.keyCheckOrdered (catalog : Catalog) (table : Option Nat) : Bool :=
  let positions := table.elim (List.range catalog.length) ([·])
  (positions.filter (fun p => !(childLinks catalog.foreignKeyLinks p).isEmpty)).length ≤ 1

/-- Positions with no child links contribute no output block. The number of output
blocks is at most the number of checked positions with child links. Proof sketch:
induct on the positions and bound each table's optional contribution by one. -/
private theorem keyCheck_blocks_bound (db : Database) (positions : List Nat) :
    (db.blocks positions db.keyCheckRows).length ≤
      (positions.filter (fun p => !(childLinks db.catalog.foreignKeyLinks p).isEmpty)).length := by
  induction positions with
  | nil => simp [Database.blocks_eq]
  | cons p rest ih =>
    by_cases empty : (childLinks db.catalog.foreignKeyLinks p).isEmpty = true
    · have links : childLinks db.catalog.foreignKeyLinks p = [] := List.isEmpty_iff.mp empty
      have nilRows (t : Table) : db.keyCheckRows p t = [] := Database.keyCheckRows_nil_of_noChildLinks db p t links
      cases present : db.table p <;> simpa [Database.blocks_eq, present, nilRows, empty] using ih
    · simp only [Database.blocks_eq, List.filterMap_cons] at *
      simp [empty]
      split <;> simp_all <;> omega

/-- On every database whose catalog passes {name}`Catalog.keyCheckOrdered`, the
foreign-key check returns a list of rows. A row can report a violation. Proof sketch:
the catalog bound rules out two output blocks, the only unmodeled case. -/
theorem Database.keyCheckRows_modeled {db : Database} {table : Option Nat}
    (ordered : db.catalog.keyCheckOrdered table = true) :
    ∃ rows, (Resolved.PragmaRows.foreignKeyCheck table).rowsOn db = some rows := by
  have bound := keyCheck_blocks_bound db (db.checkPositions table)
  have limit : ((db.checkPositions table).filter (fun p =>
      !(childLinks db.catalog.foreignKeyLinks p).isEmpty)).length ≤ 1 := by
    rw [Database.checkPositions_eq]
    exact of_decide_eq_true ordered
  exact Database.foreignKeyCheckRows_some_of_blocks_bound db table (Nat.le_trans bound limit)

end Belay.Sqlite.Model
