module

public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
public import Belay.Sqlite.Model.Resolution.Scope.Resolved
public import Belay.Sqlite.Model.Mutation.Ddl.StatementConditionLaws
import all Belay.Sqlite.Model.Mutation.Ddl.StatementConditionLaws
public import Belay.Sqlite.Model.Catalog.AdmissionConditionLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
public import Belay.Sqlite.Model.Catalog.KeyReadLaws
public import Belay.Sqlite.Model.Catalog.DropKeyLaws

public section

set_option doc.verso true

/-! Conditions for keeping the four database constraint atoms over a statement. -/

namespace Belay.Sqlite.Model

/-- The condition of the statement on the database for the atom "keys unique":
* ADD COLUMN: {name}`Database.AddColumnCondition` at its table;
* DROP: {name}`Catalog.DropCondition` of the catalog at its positions;
* every other statement: nothing. -/
def Resolved.Statement.KeysCondition (database : Database) : Resolved.Statement → Prop
  | .addColumn target _ _ => database.AddColumnCondition target
  | .drop positions _ => database.catalog.DropCondition positions
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .rewrite _ | .dropColumn .. | .begin | .commit | .rollback | .insert .. | .update ..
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
  | .createTable .. | .createView .. | .createTrigger .. | .rewrite _ | .dropColumn .. | .begin | .commit | .rollback | .insert .. | .update ..
  | .upsert .. | .insertSelect .. | .delete .. | .prepareError _ | .query .. | .setting _ _ => True

/-- For every database and statement: if the statement meets its run condition
({name}`Resolved.Statement.RunCondition`), it meets the condition of the statement theorem
({name}`Resolved.Statement.KeysCondition`). The statement theorem does not use the condition of
CREATE INDEX. Proof sketch: ADD COLUMN and DROP have the same condition in both, and every other
statement has the condition {lean}`True` in the statement theorem. -/
theorem Resolved.Statement.keysCondition_of_runCondition {database : Database} :
    ∀ {statement : Resolved.Statement}, statement.RunCondition database → statement.KeysCondition database
  | .addColumn .., condition | .drop .., condition => condition
  | .createTable .., _ | .createView .., _ | .createIndex .., _ | .createTrigger .., _ | .rewrite _, _ | .dropColumn .., _ | .begin, _ | .commit, _ | .rollback, _
  | .insert .., _ | .update .., _ | .upsert .., _ | .insertSelect .., _ | .delete .., _ | .prepareError _, _ | .query .., _
  | .setting _ _, _ => trivial

/-- Whether a statement has no run condition: false for CREATE INDEX, ADD COLUMN and DROP, and
true for every other statement. For example, a script of CREATE TABLE and writes has no run
condition. -/
def Resolved.Statement.unconditioned : Resolved.Statement → Bool
  | .createIndex .. | .addColumn .. | .drop .. => false
  | .createTable .. | .createView .. | .createTrigger .. | .rewrite _ | .dropColumn .. | .begin | .commit | .rollback | .insert .. | .update ..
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

end Belay.Sqlite.Model
