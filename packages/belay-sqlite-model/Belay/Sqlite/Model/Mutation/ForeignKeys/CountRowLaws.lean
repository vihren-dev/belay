module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.Phases
public import Belay.Sqlite.Model.Mutation.ForeignKeys.Match
import all Belay.Sqlite.Model.Mutation.ForeignKeys.Phases
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every row predicate and member old row, removing all rows with its rowid reduces
the predicate count by at least one if the old row satisfies it, and by at least zero otherwise.
Duplicate rowids are allowed. Proof sketch: list induction isolates one removed occurrence. -/
theorem countP_remove_rowid (predicate : Row → Bool) (rows : List Row) (old : Row)
    (member : old ∈ rows) :
    (rows.filter (·.rowid != old.rowid)).countP predicate + (if predicate old then 1 else 0) ≤ rows.countP predicate := by
  induction rows with
  | nil => contradiction
  | cons first rest induction =>
    rcases List.mem_cons.mp member with same | later
    · subst first
      have smaller := (List.filter_sublist (p := fun row : Row => row.rowid != old.rowid) (l := rest)).countP_le (p := predicate)
      cases condition : predicate old <;> simp [condition] <;> omega
    · have smaller := induction later
      cases condition : predicate first <;> cases kept : first.rowid != old.rowid <;>
        simp [condition, kept] <;> omega

/-- For every present child and parent table, an existing parent scan with no extra rows
has the count of matching stored child rows, with the requested self-row exclusion.
Proof sketch: scan order is a permutation and does not change the filtered count. -/
theorem childRows_countP {database : Database} {link : ForeignKeyLink} {child : Table}
    (present : database.table link.child = some child) {position : Nat} {parent : CatalogTable}
    (parentAt : database.catalog.tableAt position = some parent) (key : ParentKey) (old : Row) (exclude : Bool) :
    (childRows database link key position old [] exclude).length =
      child.rows.countP (fun row => childMatches child.shape parent link key old row &&
        !(exclude && link.child == position && row.rowid == old.rowid)) := by
  simp only [childRows, present, parentAt, List.append_nil]
  rw [← List.countP_eq_length_filter]
  exact child.scanRows_perm.countP_eq _

end Belay.Sqlite.Model
