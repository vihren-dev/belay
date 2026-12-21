module

public import Belay.Sqlite.Model.Mutation.Writes.RowEngine
public import Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
public import Belay.Sqlite.Model.Mutation.Writes.RowEngineFactLaws
import all Belay.Sqlite.Model.Mutation.Writes.RowEngine
import all Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ResultLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineDeleteLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineInsertLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineUpdateLaws
import Belay.Sqlite.Model.Mutation.Triggers.RowCreditLaws

public section

set_option doc.verso true

/-! Preservation across a row operation and every nested write (ADR 0022, D3). -/

namespace Belay.Sqlite.Model

variable {invariant : Database → Prop}

/-- For every invariant with {name}`WriteLaws`, catalog, links and fuel: {name}`runRows` keeps the
invariant of the row engine ({name}`NestedRun.Keeps`). Proof sketch: induction on the fuel;
without fuel the work is undescribed; with fuel, the rows of the work run in a fold of
{name}`deleteRow_holds`, {name}`updateRow_holds` or {name}`insertRow_holds`, whose nested writes
run with one less fuel and keep the invariant by induction. -/
theorem runRows_holds (laws : WriteLaws invariant) (catalog : Catalog) (links : List ForeignKeyLink) :
    ∀ fuel, NestedRun.Keeps invariant catalog (runRows catalog links fuel)
  | 0 => fun _ _ _ _ => trivial
  | fuel + 1 => fun frame work state holds => by
    have nested := NestedRun.credited_keeps (runRows_holds laws catalog links fuel)
    cases work with
    | delete position rowids record ignore fire =>
      simp only [runRows]
      exact ResultHolds.foldlM (fun reached rowid held =>
        deleteRow_holds laws nested frame position record ignore fire held rowid) rowids state holds
    | update position change assigned changed rowids record =>
      simp only [runRows]
      exact ResultHolds.foldlM (fun reached rowid held =>
        updateRow_holds laws nested frame position change assigned changed record held rowid) rowids state holds
    | insert position rows policy clauses multiWrite record =>
      simp only [runRows]
      exact ResultHolds.foldlM (fun reached values held =>
        insertRow_holds laws nested frame position policy clauses multiWrite record held values) rows state holds

end Belay.Sqlite.Model
