module

public import Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
public import Belay.Sqlite.Model.Mutation.Ddl.StatementConditionLaws
public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import Belay.Sqlite.Model.Mutation.Ddl.AppendConstraintLaws
import all Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowLocalStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The statement theorems of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3,
slice 3): every resolved statement keeps the atom on the databases that a run keeps from its effect,
when it meets its condition. Only ADD COLUMN has a condition. The theorems are the instances of
{lit}`runStatement_rowLocal`; each assumes only its own atom. -/

namespace Belay.Sqlite.Model

/-- The statement theorem of "not null". For every clock value, counters, parameter list, resolved statement
and database: if the database satisfies {name}`Database.NotNull` and the statement meets its
condition on the database ({name}`Resolved.Statement.NotNullCondition`), the effect of
{name}`runStatement` satisfies {name}`Database.NotNull` ({name}`Effect.Satisfies`): the database of
a success, and the database that an error with {name}`ExecutionError.constraintFail` carries,
satisfy it. An error with any other reason requires nothing. It assumes nothing about the
connection, the support check ({lit}`ready`), the clock or the other atoms. Proof sketch: {name}`runStatement_rowLocal` for {name}`Table.notNullAtom`, with
{name}`Table.NotNull.appendColumn` for ADD COLUMN. -/
theorem runStatement_notNull (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
    {database : Database} (notNull : database.NotNull) (condition : statement.NotNullCondition database) :
    (runStatement clock counters parameters statement database).effect.Satisfies Database.NotNull :=
  runStatement_rowLocal Table.notNullAtom clock counters parameters statement notNull
    fun _ column _ same table _ found added => by
      subst same
      exact ((Database.EveryTable_iff _ _).mp notNull _ table found).appendColumn (condition.atTable found) added

/-- The statement theorem of "types fit". For every clock value, counters, parameter list, resolved statement
and database: if the database satisfies {name}`Database.TypesFit` and the statement meets its
condition on the database ({name}`Resolved.Statement.TypesFitCondition`), the effect of
{name}`runStatement` satisfies {name}`Database.TypesFit` ({name}`Effect.Satisfies`): the database of
a success, and the database that an error with {name}`ExecutionError.constraintFail` carries,
satisfy it. An error with any other reason requires nothing. It assumes nothing about the
connection, the support check ({lit}`ready`), the clock or the other atoms. Proof sketch: {name}`runStatement_rowLocal` for {name}`Table.typesFitAtom`, with
{name}`Table.TypesFit.appendColumn` for ADD COLUMN. -/
theorem runStatement_typesFit (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
    {database : Database} (fits : database.TypesFit) (condition : statement.TypesFitCondition database) :
    (runStatement clock counters parameters statement database).effect.Satisfies Database.TypesFit :=
  runStatement_rowLocal Table.typesFitAtom clock counters parameters statement fits
    fun _ column _ same table _ found added => by
      subst same
      exact ((Database.EveryTable_iff _ _).mp fits _ table found).appendColumn (condition.atTable found).1 (condition.atTable found).2 added

/-- The statement theorem of "checks hold". For every clock value, counters, parameter list, resolved
statement and database: if the database satisfies {name}`Database.ChecksHold` and the statement
meets its condition on the database ({name}`Resolved.Statement.ChecksHoldCondition`), the effect of
{name}`runStatement` satisfies {name}`Database.ChecksHold` ({name}`Effect.Satisfies`): the database
of a success, and the database that an error with {name}`ExecutionError.constraintFail` carries,
satisfy it. An error with any other reason requires nothing. It assumes nothing about the
connection, the support check ({lit}`ready`), the clock or the other atoms. Proof sketch: {name}`runStatement_rowLocal` for {name}`Table.checksHoldAtom`, with
{name}`Table.ChecksHold.appendColumn` for ADD COLUMN. -/
theorem runStatement_checksHold (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
    {database : Database} (holds : database.ChecksHold) (condition : statement.ChecksHoldCondition database) :
    (runStatement clock counters parameters statement database).effect.Satisfies Database.ChecksHold :=
  runStatement_rowLocal Table.checksHoldAtom clock counters parameters statement holds
    fun _ column _ same table _ found added => by
      subst same
      exact ((Database.EveryTable_iff _ _).mp holds _ table found).appendColumn (condition.atTable found).1 (condition.atTable found).2 added

end Belay.Sqlite.Model
