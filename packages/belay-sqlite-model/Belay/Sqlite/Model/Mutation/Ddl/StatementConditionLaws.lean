module

public import Belay.Sqlite.Model.Catalog.DropKeyLaws
public import Belay.Sqlite.Model.Catalog.Exec
public import Belay.Sqlite.Model.Catalog.KeyReadLaws
public import Belay.Sqlite.Model.Catalog.StoredCellLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Mutation.Ddl.ResolverCertificateLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Resolution.Exec
public import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Catalog.IndexSupportLaws
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import all Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
import all Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFactsLaws
import all Belay.Sqlite.Model.Mutation.Ddl.ResolverCertificateLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The condition of a statement on the database for the atom "not null":
* ADD COLUMN: the rows of the table at its target are wide ({name}`Database.RowsWideAt`);
* every other statement: nothing. -/
def Resolved.Statement.NotNullCondition (database : Database) : Resolved.Statement → Prop
  | .addColumn target _ _ => database.RowsWideAt target
  | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .rewrite _
  | .dropColumn .. | .drop .. | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- The condition of a statement on the database for the atom "types fit":
* ADD COLUMN: the rows of the table at its target are wide ({name}`Database.RowsWideAt`), and the
  stored default of its column fits the strict type when the table has rows
  ({name}`Database.StrictDefaultFitsAt`);
* every other statement: nothing. -/
def Resolved.Statement.TypesFitCondition (database : Database) : Resolved.Statement → Prop
  | .addColumn target column _ => database.RowsWideAt target ∧ database.StrictDefaultFitsAt target column
  | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .rewrite _
  | .dropColumn .. | .drop .. | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- The condition of a statement on the database for the atom "checks hold":
* ADD COLUMN: the rows of the table at its target are wide ({name}`Database.RowsWideAt`), and each
  CHECK constraint of the table reads only columns below its width
  ({name}`Database.ChecksReadBelowAt`);
* every other statement: nothing. -/
def Resolved.Statement.ChecksHoldCondition (database : Database) : Resolved.Statement → Prop
  | .addColumn target _ _ => database.RowsWideAt target ∧ database.ChecksReadBelowAt target
  | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .rewrite _
  | .dropColumn .. | .drop .. | .begin | .commit | .rollback | .insert ..
  | .update .. | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- For every profile, admitted database and statement: the statement meets its condition for "not null"
({name}`Resolved.Statement.NotNullCondition`) on the database. Proof sketch: the only condition is
{name}`Database.RowsWideAt` for ADD COLUMN, which {name}`Database.rowsWideAt_of_admitted` gives. -/
theorem Resolved.Statement.notNullCondition_of_admitted {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) (statement : Resolved.Statement) :
    statement.NotNullCondition database := by
  cases statement with
  | addColumn target column _ => exact database.rowsWideAt_of_admitted admitted target
  | createTableAs | createTable | createView | createIndex | createTrigger | rewrite | dropColumn | drop | begin | commit | rollback | insert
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
  | createTableAs | createTable | createView | createIndex | createTrigger | rewrite | dropColumn | drop | begin | commit | rollback | insert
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

/-! Conditions for keeping the four database constraint atoms over a statement. -/

/-- The condition of the statement on the database for the atom "keys unique":
* ADD COLUMN: {name}`Database.AddColumnCondition` at its table;
* DROP: {name}`Catalog.DropCondition` of the catalog at its positions;
* every other statement: nothing. -/
def Resolved.Statement.KeysCondition (database : Database) : Resolved.Statement → Prop
  | .addColumn target _ _ => database.AddColumnCondition target
  | .drop positions _ => database.catalog.DropCondition positions
  | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .rewrite _
  | .dropColumn .. | .begin | .commit | .rollback | .insert .. | .update ..
  | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- For the given database, the condition of a statement that a run reaches on the database
before it (owner decision of 2026-10-23 in the keys-unique status file):

* CREATE INDEX: the table of the index exists, and the index is supported for its width
  ({name}`CatalogIndex.supported`), as {name}`Catalog.supported` checks it;
* ADD COLUMN: {name}`Database.AddColumnCondition` of the target;
* DROP: {name}`Catalog.DropCondition` of the dropped positions;
* every other statement: nothing. -/
def Resolved.Statement.RunCondition (database : Database) : Resolved.Statement → Prop
  | .createIndex _ _ index =>
    ((database.catalog.tableAt index.table).any fun table => index.supported table.columns.length) = true
  | .addColumn target _ _ => database.AddColumnCondition target
  | .drop positions _ => database.catalog.DropCondition positions
  | .createTableAs .. | .createTable .. | .createView .. | .createTrigger .. | .rewrite _ | .dropColumn ..
  | .begin | .commit | .rollback | .insert .. | .update ..
  | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- For every database and statement: if the statement meets its run condition
({name}`Resolved.Statement.RunCondition`), it meets the condition of the statement theorem
({name}`Resolved.Statement.KeysCondition`). The statement theorem does not use the condition of
CREATE INDEX. Proof sketch: ADD COLUMN and DROP have the same condition in both, and every other
statement has the condition {lean}`True` in the statement theorem. -/
theorem Resolved.Statement.keysCondition_of_runCondition {database : Database} :
    ∀ {statement : Resolved.Statement}, statement.RunCondition database → statement.KeysCondition database
  | .addColumn .., condition | .drop .., condition => condition
  | .createTableAs .., _ | .createTable .., _ | .createView .., _ | .createIndex .., _ | .createTrigger .., _
  | .rewrite _, _ | .dropColumn .., _ | .begin, _ | .commit, _ | .rollback, _
  | .insert .., _ | .update .., _ | .upsert .., _ | .insertSelect .., _ | .delete .., _ | .prepareError _, _ | .query .., _
  | .setting _ _, _ => trivial

/-- Whether a statement has no run condition: false for CREATE INDEX, ADD COLUMN and DROP, and
true for every other statement. For example, a script of CREATE TABLE and writes has no run
condition. -/
def Resolved.Statement.unconditioned : Resolved.Statement → Bool
  | .createIndex .. | .addColumn .. | .drop .. => false
  | .createTableAs .. | .createTable .. | .createView .. | .createTrigger .. | .rewrite _ | .dropColumn ..
  | .begin | .commit | .rollback | .insert .. | .update ..
  | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => true

/-- For every database and statement: if the statement has no run condition
({name}`Resolved.Statement.unconditioned`), it meets its run condition on the database. Proof
sketch: a case for each statement; CREATE INDEX, ADD COLUMN and DROP contradict the hypothesis,
and every other statement has the condition {lean}`True`. -/
theorem Resolved.Statement.runCondition_of_unconditioned {database : Database} :
    ∀ {statement : Resolved.Statement}, statement.unconditioned = true → statement.RunCondition database := by
  intro statement unconditioned
  cases statement <;> first | trivial | exact nomatch unconditioned

/-- For the given database: it satisfies the four constraint atoms of {name}`Database.Valid`, each
for its own reading: {name}`Database.NotNull`, {name}`Database.TypesFit`, {name}`Database.ChecksHold`
and {name}`Database.KeysUnique`. It leaves out the facts of {name}`Database.Admitted`. -/
def Database.ConstraintAtoms (database : Database) : Prop :=
  database.NotNull ∧ database.TypesFit ∧ database.ChecksHold ∧ database.KeysUnique

/-- For every profile and database: a valid database ({name}`Database.Valid`) satisfies
{name}`Database.ConstraintAtoms`. Proof sketch: the four fields of the structure. -/
theorem Database.Valid.constraintAtoms {profile : Profile} {database : Database} (valid : database.Valid profile) :
    database.ConstraintAtoms :=
  ⟨valid.notNull, valid.typesFit, valid.check, valid.unique⟩

/-- The condition of a statement on the database for the four atoms together: the run condition of
"keys unique" ({name}`Resolved.Statement.RunCondition`: CREATE INDEX, ADD COLUMN and DROP) and the
conditions of "not null", "types fit" and "checks hold" for ADD COLUMN. All four hold. -/
def Resolved.Statement.AtomsCondition (database : Database) (statement : Resolved.Statement) : Prop :=
  statement.RunCondition database ∧ statement.NotNullCondition database ∧ statement.TypesFitCondition database ∧
    statement.ChecksHoldCondition database

/-- For every database and statement: if the statement has no run condition
({name}`Resolved.Statement.unconditioned`: it is not CREATE INDEX, ADD COLUMN or DROP), it meets
{name}`Resolved.Statement.AtomsCondition` on the database. Proof sketch: a case split on the
statement; each remaining case has four conditions that are {lit}`True`. -/
theorem Resolved.Statement.atomsCondition_of_unconditioned {database : Database} :
    ∀ {statement : Resolved.Statement}, statement.unconditioned = true → statement.AtomsCondition database := by
  intro statement unconditioned
  cases statement <;> first | exact ⟨trivial, trivial, trivial, trivial⟩ | exact nomatch unconditioned

/-- For every profile and database: it is valid under the profile ({name}`Database.Valid`) exactly when it is
admitted and satisfies the four constraint atoms ({name}`Database.ConstraintAtoms`). Proof sketch: the fields
of the structure. -/
theorem Database.valid_iff {profile : Profile} {database : Database} :
    database.Valid profile ↔ database.AdmittedWith profile Database.ConstraintAtoms :=
  ⟨fun valid => ⟨valid.admitted, valid.constraintAtoms⟩,
    fun ⟨admitted, notNull, typesFit, checks, unique⟩ => ⟨admitted, notNull, checks, typesFit, unique⟩⟩

/-- For every profile: the empty database ({lean}`({} : Database)`, with no table and no row) is valid
({name}`Database.Valid`). A new connection starts from it, so the corollary applies to every run on a new
connection. Proof sketch: the catalog is empty, so it is valid, and every atom about the tables holds
because the database has no table. -/
theorem Database.valid_empty (profile : Profile) : (({} : Database)).Valid profile := by
  exact ⟨Database.admitted_empty profile, (Database.NotNull_iff _).mpr Database.everyTable_empty,
    Database.everyTable_empty, (Database.TypesFit_iff _).mpr Database.everyTable_empty,
    Database.everyTable_empty⟩

/-- Key uniqueness for ADD COLUMN requires the condition at the target.
Proof sketch: reduce the ADD COLUMN case. -/
theorem Resolved.Statement.KeysCondition.addColumn {database : Database} {target : Nat}
    {column : CatalogColumn} {refuses : Bool}
    (holds : Resolved.Statement.KeysCondition database (.addColumn target column refuses)) :
    database.AddColumnCondition target := holds

/-- DROP must keep the keys valid at the surviving positions.
Proof sketch: reduce the DROP case. -/
theorem Resolved.Statement.KeysCondition.drop {database : Database} {positions : List Nat}
    {rules : Option Resolved.WriteRules}
    (holds : Resolved.Statement.KeysCondition database (.drop positions rules)) :
    database.catalog.DropCondition positions := holds

/-- UPSERT has no extra run condition, including for rows from an INSERT SELECT.
Proof sketch: reduce the UPSERT arm of the condition. -/
theorem Resolved.Statement.runCondition_upsert {database : Database} :
    ∀ {target rows clauses returning algorithm subqueries rules},
      (Resolved.Statement.upsert target rows clauses returning algorithm subqueries rules).RunCondition database := by
  intros
  trivial

/-- The four constraint atoms are independent requirements.
Proof sketch: unfold the conjunction of database facts. -/
theorem Database.constraintAtoms_iff (database : Database) :
    database.ConstraintAtoms ↔
      database.NotNull ∧ database.TypesFit ∧ database.ChecksHold ∧ database.KeysUnique := Iff.rfl

/-- Each constraint atom has its own statement premise.
Proof sketch: unfold the conjunction of statement conditions. -/
theorem Resolved.Statement.atomsCondition_iff (statement : Resolved.Statement) (database : Database) :
    statement.AtomsCondition database ↔ statement.RunCondition database ∧
      statement.NotNullCondition database ∧ statement.TypesFitCondition database ∧
      statement.ChecksHoldCondition database := Iff.rfl

/-- UPSERT needs no extra premise for the four constraint atoms.
Proof sketch: UPSERT is unconditioned for every database. -/
theorem Resolved.Statement.atomsCondition_upsert {database : Database} :
    ∀ {target rows clauses returning algorithm subqueries rules},
      (Resolved.Statement.upsert target rows clauses returning algorithm subqueries rules).AtomsCondition database := by
  intros
  exact Resolved.Statement.atomsCondition_of_unconditioned (by rfl)

/-! The conditions of the statement theorems of slices 2 and 3 for a statement that the resolver made
(ADR 0022, D3, slice 4). For an admitted database, a statement whose catalog after it is valid, and a
statement that meets {lit}`Resolved.Statement.SchemaLink`, the run condition of "keys unique" and the
conditions of "not null", "types fit" and "checks hold" hold. The run theorems of {lit}`runScriptFrom`
use them, so they ask for no hypothesis on the statements of the script. -/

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
  | createTableAs | createTable | createView | createTrigger | rewrite | dropColumn | begin | commit
  | rollback | insert | update | upsert | insertSelect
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
  | createTableAs | createTable | createView | createIndex | createTrigger | rewrite | dropColumn | drop | begin | commit | rollback | insert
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

/-- The conditions hold exactly when the table exists, neither the table name nor the index
name is reserved, the index name is unused in the catalog, the keys and filter resolve in the
table scope, and the stored rows satisfy the uniqueness check if the index is unique.
Proof sketch: unfold the success condition for the supplied index. -/
theorem createIndexConditions_iff (context : ResolveContext) (database : Database)
    (name : Identifier) (unique : Bool) (tableName : Identifier)
    (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr) :
    CreateIndexConditions context database name unique tableName terms filter ↔
  ∃ position table keys resolvedFilter,
    database.catalog.findTable tableName = some (position, table) ∧
    reservedName tableName = false ∧ reservedName name = false ∧ database.catalog.find name = none ∧
    indexKeys context.profile.dqsDdl (Scope.single tableName table.columns !table.withoutRowid) table.columns terms = .ok keys ∧
    indexFilter context.profile.dqsDdl (Scope.single tableName table.columns !table.withoutRowid) filter = .ok resolvedFilter ∧
    (unique = true → LiteralData.uniqueRows
      ({ table := position, keys, unique, filter := resolvedFilter } : CatalogIndex).uniqueKey
      (database.rows.getD position []) = true) := Iff.rfl

end Belay.Sqlite.Model
