module

public import Belay.Sqlite.Model.Execution.Dispatch.Footprints
public import Belay.Sqlite.Model.Query.Exec

public section

set_option doc.verso true

/-! Translate resolved scans into physical table reads. The focused
catalog precedes the appended inputs in the ordinary scan frame. -/

namespace Belay.Sqlite.Model

/-- Look up a live table by its position in the scan frame, using the
same focus and extra operands as {name}`scanFrame`. For example, a TEMP
read can use position zero while an appended MAIN read uses the next
position. Require an unambiguous lookup back to the original table. -/
def SchemaPlan.scanLocation (p : SchemaPlan) (id : Int) (h : SqliteHandle) (pos : Nat) :
    Option RowLocation := do
  let images := h.session.state.database
  let focus ← images.get p.slot
  let n := focus.catalog.length
  let ref ← if pos < n then some (ObjectRef.mk (.current p.slot) pos) else p.inputs[pos - n]?
  let slot ← match ref.origin with
    | .current slot => some slot
    | .initial _ => none
  let db ← images.get slot
  let obj ← db.catalog[ref.position]?
  let (actual, _) ← db.catalog.findTable obj.name
  guard (actual == ref.position)
  return ⟨.live id slot, obj.name⟩

/-- Collect full table dependencies for every source in one resolved
SELECT and its nested queries. Refuse an unavailable image, initial
state or a pragma whose own dependencies have not been established. -/
def SchemaPlan.queryFootprint (p : SchemaPlan) (id : Int) (h : SqliteHandle) : Footprint :=
  if p.checkAll then .wholeSystem else
  match p.statement with
  | .query q nested =>
    let reads := (q.dependencies nested).mapM fun
      | .current pos => ReadRequirement.layout <$> p.scanLocation id h pos
      | .initial _ | .pragma _ => none
    match reads with
    | none => .wholeSystem
    | some rs => .known rs []
  | .begin | .rollback | .commit | .setting .. | .createTable .. | .createView ..
  | .createTrigger .. | .createIndex .. | .addColumn .. | .drop .. | .rewrite ..
  | .dropColumn .. | .insert .. | .update .. | .upsert .. | .delete ..
  | .createTableAs .. | .insertSelect .. | .prepareError .. => .wholeSystem

/-- Check that a known footprint has no writes and that all read addresses
are disjoint from the unresolved groups.
A read-only call with no variable inputs may retain all components. -/
def Footprint.avoids (f : Footprint) (groups : List RowGroup) : Bool :=
  match f with
  | .wholeSystem => false
  | .known reads writes =>
    writes.isEmpty && reads.all fun r => groups.all fun g =>
      g.locations.all fun loc => decide (r.location.address ≠ loc.address)

end Belay.Sqlite.Model
