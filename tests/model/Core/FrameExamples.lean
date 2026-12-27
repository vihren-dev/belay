import Belay.Core.Symbolic
import Belay.Sqlite.Model

set_option doc.verso true

/-! Check {name}`Belay.Core.Symbolic.Frame.Exact.lift` against projection
and reconstruction. The representative must preserve unrelated fields.
Exercise {name}`Belay.Sqlite.Model.Footprint.tryAgree`,
{name}`Belay.Sqlite.Model.Footprint.checked` and
{name}`Belay.Sqlite.Model.ReadRequirement.agrees` across layout, bag,
count and point reads. Distinguish missing images from absent keys and
refuse stale patches or duplicate addresses. -/

namespace Belay.Core.Symbolic
namespace Frame

/-- Example: the first field determines a read and an increment. One
representative suffices for all states with the same first field, even when
the other field ranges over all natural numbers. -/
example (n : Nat) :
    let f : Frame (Nat × Nat) Nat Nat := ⟨Prod.fst, fun s d => (d, s.2)⟩
    let back : Readback f := ⟨fun _ u => u.1, by intros; rfl⟩
    let inc : Nat × Nat → ND (Run (Nat × Nat) Unit Unit Nat) :=
      fun s => pure ⟨[], .ret s.1 (s.1 + 1, s.2)⟩
    let inputs : ND (Nat × Nat) := fun s => s.1 = n
    back.lift inc inputs (pure (n, 0)) = (inputs >>= inc) := by
  intro f back inc inputs
  have law : f.Exact inc (fun x => pure ⟨[], .ret x (x + 1)⟩) := by
    intro s
    simp [f, inc, mapState]
  exact law.lift back (fun _ h => ⟨(n, 0), rfl, h⟩)

end Frame
end Belay.Core.Symbolic

namespace FootprintExamples

open Belay.Sqlite.Model

/-- A committed table with a fixed key range and varying payloads. -/
private def system (payload : List Int) : SqliteSystem :=
  let t : Table := { shape := { columns := [{ name := name! "v", declaredType := none }] }
                     rows := payload.zipIdx.map fun (x,i) => ⟨i + 1, [.integer x]⟩ }
  { files := [("db", Database.ofTables [(name! "t", t)])] }

/-- Read the same table in each witness, without relying on a handle. -/
private def loc : RowLocation := ⟨.file "db", name! "t"⟩

/-- Try one read requirement with a fixed original system. -/
private def compareRead (r : ReadRequirement) (t : SqliteSystem) :=
  Footprint.tryAgree (.known [r] []) (system [1,1,2]) t

#guard compareRead (.layout loc) (system [2,1,1]) == some false
#guard compareRead (.bag loc) (system [2,1,1]) == some true
#guard compareRead (.bag loc) (system [2,1,2]) == some false
#guard compareRead (.count loc) (system [2,1,2]) == some true
#guard compareRead (.point loc 1) (system [2,1,1]) == some false
#guard compareRead (.point loc 2) (system [2,1,1]) == some true
#guard compareRead (.point loc 4) (system []) == some true
#guard compareRead (.point loc 4) .empty == none
#guard Footprint.tryAgree (.known [] [loc]) (system [1]) (system []) [⟨loc, [], []⟩] == none
#guard Footprint.tryAgree (.known [] [loc]) (system []) (system []) [⟨loc, [], []⟩, ⟨loc, [], []⟩] == none

end FootprintExamples
