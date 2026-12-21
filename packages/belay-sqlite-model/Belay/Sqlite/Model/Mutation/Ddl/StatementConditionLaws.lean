module

public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Catalog.DatabaseFacts
public import Belay.Sqlite.Model.Resolution.Ddl.ResolveAddColumn
public import Belay.Sqlite.Model.Resolution.Scope.Resolved
import Belay.Sqlite.Model.Catalog.ValidKeyReadLaws
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumnConditionsLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The condition of a statement on the database for the atom "not null":
* ADD COLUMN: the rows of the table at its target are wide ({name}`Database.RowsWideAt`);
* every other statement: nothing. -/
def Resolved.Statement.NotNullCondition (database : Database) : Resolved.Statement → Prop
  | .addColumn target _ _ => database.RowsWideAt target
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .rewrite _ | .dropColumn .. | .drop .. | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- The condition of a statement on the database for the atom "types fit":
* ADD COLUMN: the rows of the table at its target are wide ({name}`Database.RowsWideAt`), and the
  stored default of its column fits the strict type when the table has rows
  ({name}`Database.StrictDefaultFitsAt`);
* every other statement: nothing. -/
def Resolved.Statement.TypesFitCondition (database : Database) : Resolved.Statement → Prop
  | .addColumn target column _ => database.RowsWideAt target ∧ database.StrictDefaultFitsAt target column
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .rewrite _ | .dropColumn .. | .drop .. | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- The condition of a statement on the database for the atom "checks hold":
* ADD COLUMN: the rows of the table at its target are wide ({name}`Database.RowsWideAt`), and each
  CHECK constraint of the table reads only columns below its width
  ({name}`Database.ChecksReadBelowAt`);
* every other statement: nothing. -/
def Resolved.Statement.ChecksHoldCondition (database : Database) : Resolved.Statement → Prop
  | .addColumn target _ _ => database.RowsWideAt target ∧ database.ChecksReadBelowAt target
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .rewrite _ | .dropColumn .. | .drop .. | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- For every profile, admitted database and statement: the statement meets its condition for "not null"
({name}`Resolved.Statement.NotNullCondition`) on the database. Proof sketch: the only condition is
{name}`Database.RowsWideAt` for ADD COLUMN, which {name}`Database.rowsWideAt_of_admitted` gives. -/
theorem Resolved.Statement.notNullCondition_of_admitted {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) (statement : Resolved.Statement) :
    statement.NotNullCondition database := by
  cases statement with
  | addColumn target column _ => exact database.rowsWideAt_of_admitted admitted target
  | createTable | createView | createIndex | createTrigger | rewrite | dropColumn | drop | begin | commit | rollback | insert
  | update | upsert | insertSelect | delete | prepareError | query | setting => trivial

/-- For every profile, admitted database and statement: the statement meets its condition for "checks hold"
({name}`Resolved.Statement.ChecksHoldCondition`) on the database. Proof sketch: for ADD COLUMN the rows are
wide ({name}`Database.rowsWideAt_of_admitted`) and the valid catalog gives the reading of the CHECKs
({name}`Database.checksReadBelowAt_of_valid`). -/
theorem Resolved.Statement.checksHoldCondition_of_admitted {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) (statement : Resolved.Statement) :
    statement.ChecksHoldCondition database := by
  cases statement with
  | addColumn target column _ =>
    exact ⟨database.rowsWideAt_of_admitted admitted target,
      Database.checksReadBelowAt_of_valid admitted.catalogSupported target⟩
  | createTable | createView | createIndex | createTrigger | rewrite | dropColumn | drop | begin | commit | rollback | insert
  | update | upsert | insertSelect | delete | prepareError | query | setting => trivial

/-- Read the ADD COLUMN premises for {name}`Resolved.Statement.NotNullCondition` at the target.
Proof sketch: specialize the condition to the table found at the target. -/
theorem Resolved.Statement.NotNullCondition.atTable {database : Database} {target : Nat}
    {column : CatalogColumn} {refuses : Bool} {table : Table}
    (condition : (Resolved.Statement.addColumn target column refuses).NotNullCondition database)
    (found : database.table target = some table) :
    table.RowsWide := by
  exact (Database.RowsWideAt_iff _ _).mp condition table found

/-- Read the ADD COLUMN premises for {name}`Resolved.Statement.TypesFitCondition` at the target.
Proof sketch: specialize the condition to the table found at the target. -/
theorem Resolved.Statement.TypesFitCondition.atTable {database : Database} {target : Nat}
    {column : CatalogColumn} {refuses : Bool} {table : Table}
    (condition : (Resolved.Statement.addColumn target column refuses).TypesFitCondition database)
    (found : database.table target = some table) :
    table.RowsWide ∧ (table.rows ≠ [] → strictDefaultFits column = true) := by
  exact ⟨(Database.RowsWideAt_iff _ _).mp condition.1 table found, condition.2 table found⟩

/-- Read the ADD COLUMN premises for {name}`Resolved.Statement.ChecksHoldCondition` at the target.
Proof sketch: specialize the condition to the table found at the target. -/
theorem Resolved.Statement.ChecksHoldCondition.atTable {database : Database} {target : Nat}
    {column : CatalogColumn} {refuses : Bool} {table : Table}
    (condition : (Resolved.Statement.addColumn target column refuses).ChecksHoldCondition database)
    (found : database.table target = some table) :
    table.RowsWide ∧
      ∀ check ∈ table.shape.allChecks, check.condition.readsBelow table.shape.columns.length = true := by
  exact ⟨(Database.RowsWideAt_iff _ _).mp condition.1 table found,
    (Database.ChecksReadBelowAt_iff _ _).mp condition.2 table found⟩

end Belay.Sqlite.Model
