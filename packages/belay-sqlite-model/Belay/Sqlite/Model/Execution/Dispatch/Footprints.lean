module

public import Belay.Sqlite.Model.Execution.Dispatch.RowComponents

public section

set_option doc.verso true

/-! A footprint describes variable row contents. Hold all other context
fixed or use the whole system. Revalidate each image against its current
witness before relying on the description. -/

namespace Belay.Sqlite.Model

/-- Which variation in a physical table can affect this operation. -/
inductive ReadRequirement where
  /-- All rows, including their physical keys and order. -/
  | layout (loc : RowLocation)
  /-- The payloads with multiplicities, independent of order and physical keys. -/
  | bag (loc : RowLocation)
  /-- Only the number of rows. -/
  | count (loc : RowLocation)
  /-- The payload at a physical key, including the possibility of absence. -/
  | point (loc : RowLocation) (key : Int)
  deriving DecidableEq

/-- Possible row reads and writes. Use the whole system whenever the local
description is unknown or its prerequisites do not hold. -/
inductive Footprint where
  /-- Require all listed reads. Allow a write at any listed location. -/
  | known (reads : List ReadRequirement) (writes : List RowLocation)
  /-- Resolve all uncertainty with the ordinary semantics. -/
  | wholeSystem
  deriving DecidableEq

namespace ReadRequirement

/-- Recheck this image before consulting its variable contents. -/
@[expose] def location : ReadRequirement → RowLocation
  | .layout loc | .bag loc | .count loc | .point loc _ => loc

/-- The selected rows, empty for an absent key. Retain all matches even
if the supplied image violates physical key uniqueness. -/
@[expose] def atKey (key : Int) (rows : List Row) : List Row :=
  rows.filter (fun row => row.rowid == key)

/-- For every read requirement and pair of systems, compare the two
{name}`RowLocation.read` results at the specified location.
Two missing images agree in every case. Exactly one missing image
always fails agreement. For two present images the following rules apply.
* {name}`ReadRequirement.layout` requires identical ordered rows, including keys.
* {name}`ReadRequirement.bag` requires the lists of {name}`Row.values`
  to satisfy {name}`List.Perm`, preserving multiplicities.
* {name}`ReadRequirement.count` requires equal row counts.
* {name}`ReadRequirement.point` requires equal {name}`atKey` results at
  the specified key. Two empty matches agree. -/
@[expose] def Agrees (r : ReadRequirement) (s t : SqliteSystem) : Prop :=
  match r with
  | .layout loc => loc.read s = loc.read t
  | .bag loc => Option.Rel (fun a b => (a.map Row.values).Perm (b.map Row.values))
      (loc.read s) (loc.read t)
  | .count loc => (loc.read s).map List.length = (loc.read t).map List.length
  | .point loc k => (loc.read s).map (atKey k) = (loc.read t).map (atKey k)

/-- Test local agreement without enumerating any alternative systems.
Missing images still require a separate applicability check. -/
@[expose] def agrees (r : ReadRequirement) (s t : SqliteSystem) : Bool :=
  match r with
  | .layout loc => loc.read s == loc.read t
  | .bag loc =>
    match loc.read s, loc.read t with
    | some a, some b => (a.map Row.values).isPerm (b.map Row.values)
    | none, none => true
    | _, _ => false
  | .count loc => (loc.read s).map List.length == (loc.read t).map List.length
  | .point loc k => (loc.read s).map (atKey k) == (loc.read t).map (atKey k)

end ReadRequirement

namespace Footprint

/-- Combine demands on the same input. A sequence of statements requires
a separate argument that relates the intermediate state to this input. -/
@[expose] def combine : Footprint → Footprint → Footprint
  | .known r w, .known r' w' => .known (r ++ r') (w ++ w')
  | .wholeSystem, _ | .known .., .wholeSystem => .wholeSystem

/-- A local description is usable only if each referenced table exists.
For an expected patch, also check distinct physical addresses and every
prior layout. Any missing or stale image forces ordinary evaluation. -/
@[expose] def checked (f : Footprint) (s : SqliteSystem) (expected : LayoutAssignment := []) :
    Footprint :=
  match f with
  | .wholeSystem => .wholeSystem
  | .known reads writes =>
    if reads.all (fun r => (r.location.read s).isSome) &&
       writes.all (fun loc => (loc.read s).isSome) &&
       decide (expected.map (·.location.address)).Nodup &&
       expected.all (fun x => x.location.read s == some x.before)
    then f else .wholeSystem

/-- For every footprint and pair of systems, {name}`Footprint.known`
requires {name}`ReadRequirement.Agrees` on each listed read. The writes
impose no condition, and an empty read list admits every pair.
{name}`Footprint.wholeSystem` requires equality of the complete systems. -/
@[expose] def Agrees (f : Footprint) (s t : SqliteSystem) : Prop :=
  match f with
  | .known reads _ => ∀ r ∈ reads, r.Agrees s t
  | .wholeSystem => s = t

/-- For every footprint and location, {name}`Footprint.known` permits
a write there exactly when its {name}`RowLocation.address` occurs among
the listed write addresses. Reads impose no condition. An empty write
list permits no location. {name}`Footprint.wholeSystem` permits every location. -/
@[expose] def MayWrite (f : Footprint) (loc : RowLocation) : Prop :=
  match f with
  | .known _ writes => loc.address ∈ writes.map RowLocation.address
  | .wholeSystem => True

/-- Try to compare two live inputs. Validate the first witness against
the supplied patch. Require all reads and write targets in both images.
Return no decision when the caller must use the ordinary fallback. -/
@[expose] def tryAgree (f : Footprint) (s t : SqliteSystem)
    (expected : LayoutAssignment := []) : Option Bool :=
  match f with
  | .wholeSystem => none
  | .known reads _ =>
    if f.checked s expected = .wholeSystem ∨ f.checked t = .wholeSystem then none
    else some (reads.all (fun r => r.agrees s t))

end Footprint
end Belay.Sqlite.Model
