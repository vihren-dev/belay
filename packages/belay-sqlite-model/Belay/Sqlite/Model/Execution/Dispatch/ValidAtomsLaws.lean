module

public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Mutation.Ddl.StatementConditionLaws
import Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
import Belay.Sqlite.Model.Execution.Dispatch.AdmittedCatalogLaws
import Belay.Sqlite.Model.Mutation.Ddl.AppendConstraintLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedRowAtomLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueSchemaLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Frame.StatementKeepsLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The statement theorems of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3,
slice 3): every resolved statement keeps the atom on the databases that a run keeps from its effect,
when it meets its condition. Only ADD COLUMN has a condition. The theorems are the instances of
{lit}`runStatement_rowLocal`; each assumes only its own atom. -/

namespace Belay.Sqlite.Model

variable {sourceImage : Database}

/-- The statement theorem of "not null". For every read image, clock value, counters, parameter list, resolved statement
and database: if the database satisfies {name}`Database.NotNull` and the statement meets its
condition on the database ({name}`Resolved.Statement.NotNullCondition`), the effect of
{name}`runStatement` satisfies {name}`Database.NotNull` ({name}`Effect.Satisfies`): the database of
a success, and the database that an error with {name}`ExecutionError.constraintFail` carries,
satisfy it. An error with any other reason requires nothing. It assumes nothing about the
connection, the support check ({lit}`ready`), the clock or the other atoms. Proof sketch: {name}`runStatement_rowLocal` for {name}`Table.notNullAtom`, with
{name}`Table.NotNull.appendColumn` for ADD COLUMN. -/
theorem runStatement_notNull (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
    {database : Database} (notNull : database.NotNull) (condition : statement.NotNullCondition database) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.NotNull :=
  runStatement_rowLocal Table.notNullAtom clock counters parameters statement notNull
    fun _ column _ same table _ found added => by
      subst same
      exact ((Database.EveryTable_iff _ _).mp notNull _ table found).appendColumn (condition.atTable found) added

/-- The statement theorem of "types fit". For every read image, clock value, counters, parameter list, resolved statement
and database: if the database satisfies {name}`Database.TypesFit` and the statement meets its
condition on the database ({name}`Resolved.Statement.TypesFitCondition`), the effect of
{name}`runStatement` satisfies {name}`Database.TypesFit` ({name}`Effect.Satisfies`): the database of
a success, and the database that an error with {name}`ExecutionError.constraintFail` carries,
satisfy it. An error with any other reason requires nothing. It assumes nothing about the
connection, the support check ({lit}`ready`), the clock or the other atoms. Proof sketch: {name}`runStatement_rowLocal` for {name}`Table.typesFitAtom`, with
{name}`Table.TypesFit.appendColumn` for ADD COLUMN. -/
theorem runStatement_typesFit (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
    {database : Database} (fits : database.TypesFit) (condition : statement.TypesFitCondition database) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.TypesFit :=
  runStatement_rowLocal Table.typesFitAtom clock counters parameters statement fits
    fun _ column _ same table _ found added => by
      subst same
      exact ((Database.EveryTable_iff _ _).mp fits _ table found).appendColumn (condition.atTable found).1 (condition.atTable found).2 added

/-- The statement theorem of "checks hold". For every read image, clock value, counters, parameter list, resolved
statement and database: if the database satisfies {name}`Database.ChecksHold` and the statement
meets its condition on the database ({name}`Resolved.Statement.ChecksHoldCondition`), the effect of
{name}`runStatement` satisfies {name}`Database.ChecksHold` ({name}`Effect.Satisfies`): the database
of a success, and the database that an error with {name}`ExecutionError.constraintFail` carries,
satisfy it. An error with any other reason requires nothing. It assumes nothing about the
connection, the support check ({lit}`ready`), the clock or the other atoms. Proof sketch: {name}`runStatement_rowLocal` for {name}`Table.checksHoldAtom`, with
{name}`Table.ChecksHold.appendColumn` for ADD COLUMN. -/
theorem runStatement_checksHold (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
    {database : Database} (holds : database.ChecksHold) (condition : statement.ChecksHoldCondition database) :
    (runStatement clock counters parameters statement database none sourceImage).effect.Satisfies Database.ChecksHold :=
  runStatement_rowLocal Table.checksHoldAtom clock counters parameters statement holds
    fun _ column _ same table _ found added => by
      subst same
      exact ((Database.EveryTable_iff _ _).mp holds _ table found).appendColumn (condition.atTable found).1 (condition.atTable found).2 added

/-! Independent NOT NULL, type and CHECK preservation evidence for generic run laws.
Each atom keeps its ADD COLUMN condition. Surface callers can derive those conditions
from admission through the generic helper in {lit}`ScriptRunConstraints`. -/

/-- Each materialization preserves every row-local atom that held on all input tables.
Proof sketch: create an empty table with the atom and apply the checked write law. -/
private theorem Materialized.rowLocal {database db : Database} {target : Nat} {name : Identifier}
    {shape : CatalogTable} {atom : Table → Prop} (copy : Materialized database target name shape db)
    (localAtom : RowLocalAtom atom) (every : database.EachTable atom) : db.EachTable atom :=
  copy.preserve localAtom.facts.laws (copy.created (runStatement_create_tableAtom localAtom.toTableAtom
    0 {} [] _ every (.inl ⟨target, name, shape, rfl⟩)))

/-- The statement theorem of "not null" in the form of {name}`StatementKeeps`, for the condition of
{name}`Resolved.Statement.NotNullCondition`. For every clock value, counters, parameter list, resolved statement
and database: if the database satisfies {name}`Database.NotNull` and the statement meets its condition
on the database, every admitted execution of the statement ({name}`StatementRun.effects` of
{name}`runStatement`: its own run and all its alternative executions) has an effect that
satisfies {name}`Database.NotNull` ({name}`Effect.Satisfies`): the database of a success, and the database that an
error with {name}`ExecutionError.constraintFail` carries, satisfy it. An error with any other reason requires
nothing. Proof sketch: {name}`runStatement_notNull` for the own run, and {name}`StatementKeeps.ofOwnRun` for the
alternative executions of INSERT SELECT and CREATE TABLE AS SELECT. The latter uses the row-local write law. -/
theorem notNull_statementKeeps : StatementKeeps Database.NotNull fun _ _ _ statement database => statement.NotNullCondition database :=
  StatementKeeps.ofOwnRun (fun clock counters parameters statement _ holds condition => runStatement_notNull clock counters parameters statement holds condition)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ((Resolved.Statement.atomsCondition_iff _ _).mp Resolved.Statement.atomsCondition_upsert).2.1)
    (fun _ _ _ _ _ _ _ _ _ _ held _ _ member =>
      materialized_satisfies member fun _ copy => copy.rowLocal Table.notNullAtom held)

/-- The statement theorem of "types fit" in the form of {name}`StatementKeeps`, for the condition of
{name}`Resolved.Statement.TypesFitCondition`. For every clock value, counters, parameter list, resolved statement
and database: if the database satisfies {name}`Database.TypesFit` and the statement meets its condition
on the database, every admitted execution of the statement ({name}`StatementRun.effects` of
{name}`runStatement`: its own run and all its alternative executions) has an effect that
satisfies {name}`Database.TypesFit` ({name}`Effect.Satisfies`): the database of a success, and the database that an
error with {name}`ExecutionError.constraintFail` carries, satisfy it. An error with any other reason requires
nothing. Proof sketch: {name}`runStatement_typesFit` for the own run, and {name}`StatementKeeps.ofOwnRun` for the
alternative executions of INSERT SELECT and CREATE TABLE AS SELECT. The latter uses the row-local write law. -/
theorem typesFit_statementKeeps : StatementKeeps Database.TypesFit fun _ _ _ statement database => statement.TypesFitCondition database :=
  StatementKeeps.ofOwnRun (fun clock counters parameters statement _ holds condition => runStatement_typesFit clock counters parameters statement holds condition)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ((Resolved.Statement.atomsCondition_iff _ _).mp Resolved.Statement.atomsCondition_upsert).2.2.1)
    (fun _ _ _ _ _ _ _ _ _ _ held _ _ member =>
      materialized_satisfies member fun _ copy => copy.rowLocal Table.typesFitAtom held)

/-- The statement theorem of "checks hold" in the form of {name}`StatementKeeps`, for the condition of
{name}`Resolved.Statement.ChecksHoldCondition`. For every clock value, counters, parameter list, resolved statement
and database: if the database satisfies {name}`Database.ChecksHold` and the statement meets its condition
on the database, every admitted execution of the statement ({name}`StatementRun.effects` of
{name}`runStatement`: its own run and all its alternative executions) has an effect that
satisfies {name}`Database.ChecksHold` ({name}`Effect.Satisfies`): the database of a success, and the database that an
error with {name}`ExecutionError.constraintFail` carries, satisfy it. An error with any other reason requires
nothing. Proof sketch: {name}`runStatement_checksHold` for the own run, and {name}`StatementKeeps.ofOwnRun` for the
alternative executions of INSERT SELECT and CREATE TABLE AS SELECT. The latter uses the row-local write law. -/
theorem checksHold_statementKeeps : StatementKeeps Database.ChecksHold fun _ _ _ statement database => statement.ChecksHoldCondition database :=
  StatementKeeps.ofOwnRun (fun clock counters parameters statement _ holds condition => runStatement_checksHold clock counters parameters statement holds condition)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ((Resolved.Statement.atomsCondition_iff _ _).mp Resolved.Statement.atomsCondition_upsert).2.2.2)
    (fun _ _ _ _ _ _ _ _ _ _ held _ _ member =>
      materialized_satisfies member fun _ copy => copy.rowLocal Table.checksHoldAtom held)

/-! The conjunction of NOT NULL, type, CHECK and unique-key invariants, with their
combined statement condition and preservation evidence. Generic run laws lift that evidence;
{lit}`ScriptRunConstraints` derives surface conditions from admission and resolution. -/

/-- The statement theorem of the four atoms together for every read function, in the form of {name}`StatementKeeps`, for the
condition {name}`Resolved.Statement.AtomsCondition`. For every clock value, counters, parameter list,
resolved statement and database: if the database satisfies {name}`Database.ConstraintAtoms` and the
statement meets its condition on the database, every effect of {name}`runStatement` satisfies
{name}`Database.ConstraintAtoms` ({name}`Effect.Satisfies`): the database of a success, and the
database that an error with {name}`ExecutionError.constraintFail` carries, satisfy it. An error with
any other reason requires nothing. Proof sketch: {name}`Effect.satisfies_and` of
{name}`runStatement_notNull`, {name}`runStatement_typesFit`, {name}`runStatement_checksHold` and
{name}`runStatement_keysUnique`. For each materialized copy, combine the three row-local
laws with the key preservation law. -/
theorem constraintAtoms_statementKeeps (read : Database → Database := id) :
    StatementKeeps Database.ConstraintAtoms (fun _ _ _ statement database => statement.AtomsCondition database) read :=
  StatementKeeps.ofOwnRun (fun clock counters parameters statement database atoms condition =>
    let atoms := database.constraintAtoms_iff.mp atoms
    let condition := (statement.atomsCondition_iff database).mp condition
    by
    have eq : Database.ConstraintAtoms = fun db => db.NotNull ∧ db.TypesFit ∧ db.ChecksHold ∧ db.KeysUnique :=
      funext fun db => propext db.constraintAtoms_iff
    rw [eq]
    exact Effect.satisfies_and (runStatement_notNull clock counters parameters statement atoms.1 condition.2.1)
      (runStatement_typesFit clock counters parameters statement atoms.2.1 condition.2.2.1)
      (runStatement_checksHold clock counters parameters statement atoms.2.2.1 condition.2.2.2)
      (runStatement_keysUnique clock counters parameters statement atoms.2.2.2
        (Resolved.Statement.keysCondition_of_runCondition condition.1)))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Resolved.Statement.atomsCondition_upsert)
    (fun _ _ _ _ _ _ _ _ _ database held _ _ member => materialized_satisfies member fun db copy =>
      let atoms := database.constraintAtoms_iff.mp held
      db.constraintAtoms_iff.mpr ⟨copy.rowLocal Table.notNullAtom atoms.1,
        copy.rowLocal Table.typesFitAtom atoms.2.1, copy.rowLocal Table.checksHoldAtom atoms.2.2.1,
        copy.keysUnique atoms.2.2.2⟩)

end Belay.Sqlite.Model
