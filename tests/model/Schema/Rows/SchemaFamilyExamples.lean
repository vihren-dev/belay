import Belay.Sqlite.Model

set_option doc.verso true

/-! Check {name}`Belay.Sqlite.Model.Schemas` lookup by name and slot,
extension, mapping and replacement. Schema identities must survive mapping and local writes. Exercise two
nonconsecutive slots so that list positions cannot stand in for identities. -/

namespace Belay.Sqlite.Model.SchemaFamilyExamples

/-- Two distinct values at the built-in slots. -/
def base := Schemas.pair 1 2

/-- A family with slot 9 preceding slot 3. -/
def four : Option (Schemas Nat) := do
  let first ← base.extend ⟨9, name! "Aux", 3⟩
  first.extend ⟨3, name! "Extra", 4⟩

#guard base.named (name! "MaIN") == some .main
#guard base.named (name! "TeMP") == some .temp
#guard base.named (name! "temporary") == none
#guard (base.extend ⟨0, name! "TEMP", 0⟩).isNone
#guard (base.replace (.attached 3) 9).isNone
#guard (four.bind (·.named (name! "AUX"))) == some (.attached 9)
#guard (four.bind (·.extend ⟨5, name! "extra", 8⟩)).isNone
#guard (four.bind (·.extend ⟨9, name! "new", 8⟩)).isNone
#guard (four.map (fun s => s.attached.map (·.slot))) == some [9, 3]
#guard (four.bind fun s => (s.map Nat.succ).get (.attached 3)) == some 5
#guard (four.bind fun s => (s.replace (.attached 9) 7).bind (·.get (.attached 3))) == some 4
#guard (four.bind fun s => (s.replace (.attached 9) 7).bind (·.get (.attached 9))) == some 7

end Belay.Sqlite.Model.SchemaFamilyExamples
