module

public import Belay.Sqlite.Model.Execution.Dispatch.WriteOutcome
public import Belay.Sqlite.Model.Mutation.Writes.WriteReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteOutcome
import all Belay.Sqlite.Model.Execution.State.Outcome

public section

set_option doc.verso true

/-! Connects successful INSERT readiness checks to their statement outcomes. -/

namespace Belay.Sqlite.Model

/-- For every database, target, keys, table and rows that satisfy {name}`InsertFits`: the outcome of the INSERT
({name}`insertOutcome`) succeeds with the database that {name}`Database.setRows` gives for the target and the rows of
{name}`LiteralData.inserted`. In plain words, rows that fit the table insert without an error. The theorem does not
relate the target, the table and the database; when the target is past the end of the row lists,
{name}`Database.setRows` leaves the database unchanged. Proof sketch: no row fails the alias check, and the
table with all rows satisfies the constraints of the keys and has distinct rowids, so {name}`insertOutcome` takes the
successful branch of {name}`checkedWrite`. -/
theorem insertOutcome_of_fits {database : Database} {target : Nat} {keys : List UniqueKey} {table : Table}
    {values : List (List Value)} (fits : InsertFits keys table values) :
    insertOutcome database target keys table values (LiteralData.inserted table values) =
      .ok (database.setRows target (LiteralData.inserted table values).rows) := by
  have passes := fits.constraints
  have aliases : values.findIdx? (LiteralData.aliasMismatch table.shape) = none := by
    simpa [List.findIdx?_eq_none_iff] using fits.aliasFree
  simp [insertOutcome, aliases, checkedWrite, passes, fits.rowidsDistinct]

end Belay.Sqlite.Model
