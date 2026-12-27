import Belay.Sqlite.Model

set_option doc.verso true

/-! Check {name}`Belay.Sqlite.Model.Resolved.Query.pointKey` against
signed rowids, parameter positions and the appended rowid column. The
ordinary run should ignore changes outside the selected key. -/

namespace PointQueryExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved

/-- Select one visible column by the hidden rowid, in either operand order. -/
private def point (left right : Expr) : Query where
  sources := [⟨.inner, .rowidTable 0, none⟩]
  filter := some (.compare .eq (some .integer) left right .binary)
  aggregate := false
  groupBy := []
  columns := [.scalar (.column 0)]
  names := ["x"]
  orderBy := []
  offset := 0
  limit := none

#guard (point (.column 1) (.literal (.integer (-5)))).pointKey [] 1 == some (-5)
#guard (point (.column 1) (.literal (.integer (-5)))).pointSlot [] 1 == some 0
#guard (point (.parameter 2) (.column 1)).pointKey [.null, .integer 3] 1 == some 3
#guard (point (.parameter 2) (.column 1)).pointKey [.integer 3] 1 == none
#guard (point (.parameter 0) (.column 1)).pointKey [.integer 3] 1 == none
#guard (point (.column 1) (.parameter 1)).pointKey [.real 0] 1 == none
#guard (point (.column 0) (.literal (.integer 1))).pointKey [] 1 == none

/-- The selected row stays fixed while the first row changes. -/
private def db (a b : Int) : Database :=
  let t : CatalogTable := { columns := [{ name := .ofString "x", declaredType := none }] }
  { ({} : Database).createTable (.ofString "t") t with
    rows := [[⟨1, [.integer a]⟩, ⟨2, [.integer b]⟩]] }

/-- Project the actual query output, omitting the unfiltered source. -/
private def observed (a b : Int) :=
  ((point (.parameter 1) (.column 1)).runOn 0 Counters.newConnection [.integer 2] (db a b) []).map
    (fun x => x.2.rows)

#guard observed 1 4 == observed 9 4
#guard observed 1 4 != observed 1 9

end PointQueryExamples
