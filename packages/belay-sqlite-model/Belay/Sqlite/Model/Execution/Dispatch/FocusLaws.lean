module

public import Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
public import Belay.Sqlite.Model.Catalog
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep

public section

set_option doc.verso true

/-! Row installation preserves resolution and transforms the two
databases of a focused connection at their respective addresses. -/

namespace Belay.Sqlite.Model.LayoutAssignment

/-- For every row lookup, image selector and database family, projecting
{name}`Database.catalog` with {name}`Schemas.map` after {name}`schemas`
gives exactly the original catalog family. For example, installing
different row orders in two attachments preserves both catalogs.

Proof sketch: each update changes rows only, so apply
{name}`Schemas.map_mapWithId_of_invariant`. -/
@[simp] theorem catalogs_schemas (f : Lookup) (image : SchemaId → RowImage)
    (db : Schemas Database) :
    (schemas f image db).map Database.catalog = db.map Database.catalog := by
  unfold schemas
  exact Schemas.map_mapWithId_of_invariant _ _ _ (by intros; rfl)

/-- For every row lookup, image selector and database family,
{name}`Schemas.ValidSlots` holds after {name}`schemas` exactly when it
held before. For example, a family with no attachments remains valid.

Proof sketch: {name}`Schemas.validSlots_mapWithId` preserves precisely
the required slot condition. -/
@[simp] theorem validSlots_schemas (f : Lookup) (image : SchemaId → RowImage)
    (db : Schemas Database) : (schemas f image db).ValidSlots ↔ db.ValidSlots := by
  unfold schemas
  exact Schemas.validSlots_mapWithId _ _

/-- For every row lookup, image selector, database family and slot,
{name}`Schemas.get` after {name}`schemas` returns the old database updated
by {name}`LayoutAssignment.database` at the selected image, or
{name}`Option.none` for an absent slot. For example, the saved TEMP
slot can use different rows from live TEMP.

Proof sketch: specialize {name}`Schemas.get_mapWithId` to the row update. -/
@[simp] theorem get_schemas (f : Lookup) (image : SchemaId → RowImage)
    (db : Schemas Database) (slot : SchemaId) :
    (schemas f image db).get slot = (db.get slot).map (database f (image slot)) := by
  unfold schemas
  exact Schemas.get_mapWithId _ _ _

/-- Apply the row lookup for one handle and slot to a focused connection.
Use the live image for the current database and the saved image for
any snapshot. This lets a query see new rows while keeping its counters,
clock and settings. For example, a TEMP read uses the TEMP images.
Use {name}`onConnection` to update all slots before focusing. -/
def onFocus (f : Lookup) (id : Int) (slot : SchemaId) (c : Connection) : Connection :=
  { c with state := { c.state with
    database := database f (.live id slot) c.state.database
    snapshot := c.state.snapshot.map (database f (.saved id slot)) } }

/-- For every row lookup, handle ID, connection and slot, applying
{name}`SchemaConnection.focus` after {name}`onConnection` gives the
original focused result mapped by {name}`onFocus`. Both sides fail
when the live slot is missing or an existing snapshot lacks that slot.
For example, without a snapshot only the live lookup must succeed.

Proof sketch: split on snapshot presence and use {name}`get_schemas`
for each required lookup. -/
theorem focus_install (f : Lookup) (id : Int) (c : SchemaConnection) (slot : SchemaId) :
    (onConnection f id c).focus slot = (c.focus slot).map (onFocus f id slot) := by
  cases snap : c.state.snapshot with
  | none =>
    cases get : c.state.database.get slot <;>
      simp [onConnection, SchemaConnection.focus, onFocus, snap, get]
  | some db =>
    cases get : c.state.database.get slot <;> cases before : db.get slot <;>
      simp [onConnection, SchemaConnection.focus, onFocus, snap, get, before]

end Belay.Sqlite.Model.LayoutAssignment
