module

public import Belay.Sqlite.Model.Catalog.RowsShapedLaws
public import Belay.Sqlite.Model.Execution.Dispatch.WriteOutcome
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedEngineLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteOutcome
import all Belay.Sqlite.Model.Execution.State.Outcome

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every database, target, keys and result table, {name}`checkedWrite` gives a database that is
{name}`Database.RowsOnlyAt` the database, when the database has a table at the target. Proof sketch:
a passed check stores the rows; a failure keeps the database. -/
theorem checkedWrite_rowsOnly {database : Database} {target : Nat} {table : Table}
    (found : database.table target = some table) (keys : List UniqueKey) (result : Table) :
    database.RowsOnlyAt target (effectDatabase (checkedWrite database target keys result)) := by
  unfold checkedWrite
  split
  · exact .setRows found _
  · exact Database.RowsOnlyAt.refl _ _

/-- For every database, target, keys, table, supplied rows and result table, {name}`insertOutcome`
gives a database that is {name}`Database.RowsOnlyAt` the database, when the database has a table at the
target. Proof sketch: a refused rowid alias keeps the database, and the other case is
{name}`checkedWrite_rowsOnly`. -/
theorem insertOutcome_rowsOnly {database : Database} {target : Nat} {table : Table}
    (found : database.table target = some table) (keys : List UniqueKey) (rows : List (List Value))
    (result : Table) :
    database.RowsOnlyAt target (effectDatabase (insertOutcome database target keys table rows result)) := by
  unfold insertOutcome
  split
  · dsimp only
    split <;> exact Database.RowsOnlyAt.refl _ _
  · exact checkedWrite_rowsOnly found keys result

end Belay.Sqlite.Model
