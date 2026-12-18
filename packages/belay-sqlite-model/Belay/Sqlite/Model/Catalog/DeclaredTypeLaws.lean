module

import all Init.Data.String.Modify
public import Belay.Sqlite.Model.Catalog.TypeAffinity
import all Belay.Sqlite.Model.Catalog.TypeAffinity
public import Belay.Sqlite.Model.Catalog.ReportedTypes
import all Belay.Sqlite.Model.Catalog.ReportedTypes
public import Belay.Sqlite.Model.Catalog.StrictTypeChecks
import all Belay.Sqlite.Model.Catalog.StrictTypeChecks

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every declared type that aliases the rowid ({name}`aliasesRowid`), the affinity of the type
({name}`affinityOf`) is INTEGER. Proof sketch: the type in capitals is INTEGER, which contains INT. -/
theorem affinityOf_of_aliasesRowid {declared : Option String} (aliases : aliasesRowid declared = true) :
    affinityOf declared = .integer := by
  cases declared with
  | none => simp [aliasesRowid] at aliases
  | some text =>
    simp only [aliasesRowid, Option.map_some, beq_iff_eq, Option.some.injEq] at aliases
    have upper : String.ofList (text.toList.map Char.toUpper) = text.toUpper := by
      simp [String.toUpper, String.map_eq_internal]
    simp only [affinityOf, upper, aliases]
    decide

/-- For every declared type that {name}`StrictType.ofReported` reads as ANY, the type is the text
{lit}`ANY`. Proof sketch: only the case for {lit}`ANY` gives that strict type. -/
theorem eq_any_of_ofReported {declared : Option String} (any : StrictType.ofReported declared = some .any) :
    declared = some "ANY" := by
  unfold StrictType.ofReported at any
  split at any <;> simp_all

/-- The ANY type cannot alias the rowid because its uppercase spelling differs from INTEGER. -/
theorem aliasesRowid_any : aliasesRowid (some "ANY") = false := by
  have upper : "ANY".toUpper ≠ "INTEGER" := by
    rw [String.toUpper, String.map_eq_internal]
    decide
  simp [aliasesRowid, upper]

/-- The canonical INTEGER spelling qualifies for rowid aliasing.
Proof sketch: Compute the uppercase spelling, then evaluate the alias test. -/
theorem aliasesRowid_integer : aliasesRowid (some "INTEGER") = true := by
  have upper : "INTEGER".toUpper = "INTEGER" := by
    rw [String.toUpper, String.map_eq_internal]
    decide
  simp [aliasesRowid, upper]

/-- Every strict column type accepts NULL. The NOT NULL constraint is checked separately.
Proof sketch: Split on the strict type. Every branch accepts NULL. -/
theorem StrictType.fits_null (kind : StrictType) : kind.fits .null = true := by
  cases kind <;> rfl

end Belay.Sqlite.Model
