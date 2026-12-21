module

public import Belay.Sqlite.Model.Mutation.Ddl.ConstraintConditionLaws
public import Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFormsLaws
public import Belay.Sqlite.Model.Mutation.Ddl.StatementConditionLaws
public import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Catalog.IndexSupportLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumnConditionsLaws
import all Belay.Sqlite.Model.Mutation.Ddl.ConstraintConditionLaws
import all Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementAppliedLaws
import all Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFormsLaws
import all Belay.Sqlite.Model.Mutation.Ddl.StatementConditionLaws
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws

public section

set_option doc.verso true

/-! The conditions of the statement theorems of slices 2 and 3 for a statement that the resolver made
(ADR 0022, D3, slice 4). For an admitted database, a statement whose catalog after it is valid, and a
statement that meets {lit}`Resolved.Statement.SchemaLink`, the run condition of "keys unique" and the
conditions of "not null", "types fit" and "checks hold" hold. The run theorems of {lit}`runScriptFrom`
use them, so they ask for no hypothesis on the statements of the script. -/

namespace Belay.Sqlite.Model

/-- For every profile, admitted database and statement: if the catalog after the statement is valid under
the limits of the profile and the statement meets {name}`Resolved.Statement.SchemaLink` on the catalog of the
database, the statement meets its run condition for "keys unique" on the database
({name}`Resolved.Statement.RunCondition`). Proof sketch: CREATE INDEX has a supported index
({name}`Catalog.createIndex_supported`); ADD COLUMN meets {name}`Database.addColumnCondition_of_admitted`;
DROP meets the closure of the link, which gives {name}`Catalog.DropCondition`. -/
theorem Resolved.Statement.runCondition_of_link {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) {statement : Resolved.Statement}
    (applied : statement.AppliedValid profile.limits database)
    (link : statement.SchemaLink database.catalog) : statement.RunCondition database := by
  cases statement with
  | createIndex target name index =>
    unfold AppliedValid at applied
    rw [Resolved.Statement.applyCatalog_eq] at applied
    exact Catalog.createIndex_supported (name := name) (limits := profile.limits) applied
  | addColumn target column _ => exact database.addColumnCondition_of_admitted admitted target
  | drop positions rules => exact Catalog.DropClosed.dropCondition link
  | createTable | createView | createTrigger | rewrite | dropColumn | begin | commit | rollback | insert | update | upsert | insertSelect
  | delete | prepareError | query | setting => trivial

/-- For every profile, admitted database and statement that meets {name}`Resolved.Statement.SchemaLink` on the
catalog of the database: the statement meets its condition for "types fit"
({name}`Resolved.Statement.TypesFitCondition`) on the database. Proof sketch: for ADD COLUMN the rows are wide
({name}`Database.rowsWideAt_of_admitted`) and the link gives the strict default
({name}`Database.strictDefaultFitsAt_of_fits`). -/
theorem Resolved.Statement.typesFitCondition_of_link {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) {statement : Resolved.Statement}
    (link : statement.SchemaLink database.catalog) : statement.TypesFitCondition database := by
  cases statement with
  | addColumn target column _ =>
    exact ⟨database.rowsWideAt_of_admitted admitted target, Database.strictDefaultFitsAt_of_fits link.2⟩
  | createTable | createView | createIndex | createTrigger | rewrite | dropColumn | drop | begin | commit | rollback | insert
  | update | upsert | insertSelect | delete | prepareError | query | setting => trivial

/-- For every profile, admitted database and statement that meets the hypotheses of
{name}`Resolved.Statement.runCondition_of_link`: the statement meets the conditions of the four atoms together
({name}`Resolved.Statement.AtomsCondition`) on the database. Proof sketch: the four conditions above. -/
theorem Resolved.Statement.atomsCondition_of_link {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) {statement : Resolved.Statement}
    (applied : statement.AppliedValid profile.limits database)
    (link : statement.SchemaLink database.catalog) : statement.AtomsCondition database :=
  ⟨statement.runCondition_of_link admitted applied link, statement.notNullCondition_of_admitted admitted,
    statement.typesFitCondition_of_link admitted link, statement.checksHoldCondition_of_admitted admitted⟩

end Belay.Sqlite.Model
