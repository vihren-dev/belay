module

public import Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! Inspect a connection without reading any table rows. Retain the
difference between an absent handle and an unknown counter. -/

namespace Belay.Sqlite.Model

/-- Classify a pager lock as SQLite reports it through
{lit}`sqlite3_txn_state`. A deferred BEGIN alone acquires no lock. -/
inductive PagerTransaction where
  /-- No transaction on this pager. -/
  | inactive
  /-- A read transaction. -/
  | read
  /-- A write transaction, including one waiting to commit. -/
  | write
  deriving DecidableEq, Repr

/-- Report writing as soon as the pager reserves a write lock.
Pending and exclusive locks remain writes. -/
def FileAccess.transaction : FileAccess → PagerTransaction
  | .unlocked => .inactive
  | .reader => .read
  | .reserved | .pending | .exclusive => .write

/-- Combine two pager states for the whole connection. The presence
of a writer takes precedence over any readers. -/
def PagerTransaction.combine : PagerTransaction → PagerTransaction → PagerTransaction
  | .write, _ | _, .write => .write
  | .read, _ | _, .read => .read
  | .inactive, .inactive => .inactive

/-- Read the counters and transaction state of a single handle
together. A missing counter value remains unknown. -/
structure ConnectionObservation where
  /-- The counters visible at this point on the connection. -/
  counters : Counters
  /-- Whether the handle is outside an explicit transaction. -/
  autocommit : Bool
  /-- MAIN pager state. -/
  main : PagerTransaction
  /-- Private TEMP pager state. -/
  temp : PagerTransaction
  /-- Maximum across all pagers, including attached schemas. -/
  transaction : PagerTransaction
  deriving DecidableEq, Repr

/-- Inspect one handle. Include every attached pager in the combined
state, even if neither MAIN nor TEMP participates in a transaction. -/
def SqliteHandle.observation (h : SqliteHandle) : ConnectionObservation :=
  let main := h.bindings.main.access.transaction
  let temp := h.bindings.temp.access.transaction
  let overall := h.bindings.attached.foldl
    (fun state slot => state.combine slot.value.access.transaction) (main.combine temp)
  ⟨h.session.state.counters, h.session.state.snapshot.isNone, main, temp, overall⟩

/-- Read the {name}`ConnectionObservation` for the open handle with this
ID. Return {name}`none` for an absent ID so the caller can distinguish
a missing handle from unknown counters. -/
def SqliteSystem.inspect (s : SqliteSystem) (id : Int) : Option ConnectionObservation :=
  (s.handles.lookup id).map SqliteHandle.observation

end Belay.Sqlite.Model
