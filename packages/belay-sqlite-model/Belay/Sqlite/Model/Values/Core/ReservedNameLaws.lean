module

public import Belay.Sqlite.Model.Values.Core.ByteText
public import Belay.Sqlite.Model.Values.Core.ReservedNames
import all Belay.Sqlite.Model.Values.Core.ReservedNames
import all Belay.Sqlite.Model.Values.Core.Identifier
import all Belay.Sqlite.Model.Values.Core.ByteText

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Each of the four schema table names has the reserved prefix.
Matching a name ignores ASCII case, as does the prefix test.
Proof sketch: Reduce each schema spelling to its folded prefix test. -/
theorem reservedName_of_schema_name {name : Identifier}
    (same : name.sameName (name! "sqlite_master") = true ∨ name.sameName (name! "sqlite_schema") = true ∨
      name.sameName (name! "sqlite_temp_master") = true ∨ name.sameName (name! "sqlite_temp_schema") = true) :
    reservedName name = true := by
  have prefixed : ∀ other : Identifier, name.sameName other = true →
      (bytes! "sqlite_").isPrefixOf other.folded = true → reservedName name = true := by
    intro other same pre
    simp only [Identifier.sameName, beq_iff_eq] at same
    simp only [reservedName, same, pre]
  rcases same with h | h | h | h <;> exact prefixed _ h (by decide)

/-- Names with identical folded bytes have the same reserved prefix test.
Proof sketch: Rewrite the folded bytes in the prefix test. -/
theorem reservedName_of_folded {left right : Identifier} (same : left.folded = right.folded) :
    reservedName left = reservedName right := by
  simp only [reservedName, same]

end Belay.Sqlite.Model
