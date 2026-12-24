module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Resolution.Ddl.StatementArmsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.CatalogChangeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.CreateObjectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Frame.ConnectionStateLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The exact step of ADD COLUMN, including each SQLite error from checking existing rows. -/

namespace Belay.Sqlite.Model

/-- For every clock, index, connection and parameter list, if the statement resolves to ADD COLUMN at the
target, an unsupported default or missing target ends the run. On a present table with rows, the
foreign-key default restriction reports a reference-column error. A generated column either fails its scan or extends each row by the computed value. Otherwise a nonconstant default permits the addition
on an empty table and reports a nonconstant-default error on a populated table. For a readable literal
default, a required NULL on a populated table reports the NULL-default error. A row that fails the column
checks reports the check-default error. Otherwise the step appends the column with the default and reports
zero changes. Each error keeps the connection and each continuing case gives one execution.
Proof sketch: reduce the resolved step and split its readiness, table and column checks. The resolution
certificate gives the settings and each effect determines the next database. -/
@[step_rule] theorem runScriptStep_addColumn_eq {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value} {after : ResolveState}
    {target : Nat} {column : CatalogColumn} {refuses : Bool}
    (found : resolveStatement context connection.resolveState statement = .ok (.addColumn target column refuses, after)) :
    runScriptStep context clock index connection statement parameters =
      let db := connection.state.database
      if column.nonConstantDefault || (readDefaultValue column).toOption.isSome then
        match db.table target with
        | none => .ended unmodeledHere
        | some table =>
          if refuses && !table.rows.isEmpty then
            .continued (.error ExecutionError.referenceColumnDefault.primaryCode) connection []
          else if let some how := column.generated then
            match generatedFailure table column how with
            | some problem => .continued (.error (ExecutionError.generatedColumn problem).primaryCode) connection []
            | none => .continued (.done 0)
                (connection.withDatabase (db.extendColumn target column (addedGeneratedValue how))) []
          else if column.nonConstantDefault then
            if table.rows.isEmpty then
              .continued (.done 0) (connection.withDatabase (db.addColumn target column .null)) []
            else .continued (.error ExecutionError.nonConstantColumnDefault.primaryCode) connection []
          else match readDefaultValue column with
            | .error _ => .ended unmodeledHere
            | .ok value =>
              if column.notNull && value == .null && !table.rows.isEmpty then
                .continued (.error ExecutionError.nullColumnDefault.primaryCode) connection []
              else if !table.rows.all (fun row => column.checks.all
                  (LiteralData.checkHolds { row with values := row.values ++ [value] })) then
                .continued (.error ExecutionError.checkColumnDefault.primaryCode) connection []
              else .continued (.done 0) (connection.withDatabase (db.addColumn target column value)) []
      else .ended unmodeledHere := by
  have ordinary : (Resolved.Statement.addColumn target column refuses).isControl = false := by simp [Resolved.Statement.isControl_eq]
  have same := (resolveStatement_certificate context connection.resolveState after statement _ found).after
  rw [ResolveState.after_of_isControl connection.resolveState ordinary] at same
  simp only [runScriptStep, runScriptStepWith, found]
  have quiet : (Resolved.Statement.addColumn target column refuses).readsClock = false := by
    simp [Resolved.Statement.readsClock, Resolved.Statement.clockExpressions_addColumn]
  have reads : (Resolved.Statement.addColumn target column refuses).counterReads = [] := by
    apply Resolved.Statement.counterReads_nil
    simp [Resolved.Statement.clockExpressions_addColumn]
  simp only [statementClock, quiet, reads, Bool.false_eq_true, ite_false, Counters.firstUnknown_nil,
    SqlState.statementRun, runStatement, Model.step, advanceRun_ordinary index _ connection.state _ ordinary]
  cases nonconstant : column.nonConstantDefault <;> cases read : readDefaultValue column <;>
    simp only [Except.toOption, Option.isSome_none, Option.isSome_some, Bool.or_self,
      Bool.or_true, Bool.true_or, Bool.false_eq_true, ite_false, ite_true,
      Bool.and_true, Bool.not_true, Bool.not_false, Option.isNone_none]
  all_goals cases present : connection.state.database.table target <;> simp only []
  all_goals repeat' first | split
  all_goals simp_all [ranScriptStep, SqlTransition.counted, SqlState.publish, Output.ofStep,
    haltError_failed, statementOutput, Resolved.Statement.returnsRows, StatementExecution.ofAlternatives,
    RunStep.withOthers, Connection.afterStep, Connection.afterError_failed, Connection.afterWrite,
    Connection.withDatabase, Connection.resolveState] <;> first | rfl | (simp [haltError]; rfl)

/-! ADD COLUMN of a column with no constraint (ADR 0017, S6). The written column has a name and
perhaps a declared type, and no DEFAULT, NOT NULL, CHECK, REFERENCES or other constraint. SQLite fills
its existing rows with NULL, and the statement needs no column check. The module gives the resolution
of such a statement and the connection that a successful step reaches. -/

/-- For every connection, table name, column definition without constraints, table at the catalog
position of the name, and error-free step of ADD COLUMN that continues: if the table's strictness
admits the declared type, the next connection is the connection with the database in which the table
has {name}`definedColumn` appended and NULL appended to every row, with some counters. In plain words, a
column without a default starts as NULL in every row, and clock, snapshot and settings stay. Proof
sketch: {name}`addColumn_resolution_cases` identifies the prepare error or the addition.
{name}`runScriptStep_prepareError_eq` contradicts the successful output in the first case.
{name}`runScriptStep_addColumn_eq` gives the next connection in the second, since a column
without constraints reads a NULL default. -/
theorem addColumn_plain_step {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection next : Connection} {parameters : List Value} {output : Output} {others : List StatementExecution}
    {tableName : Identifier} {definition : Syntax.ColumnDefinition} {position : Nat} {table : Table}
    (plain : definition.constraints = [])
    (admitted : addColumnRestriction table.shape definition = none)
    (found : connection.state.database.catalog.findTable tableName = some (position, table.shape))
    (present : connection.state.database.table position = some table)
    (step : runScriptStep context clock index connection (.addColumn tableName definition) parameters =
      .continued output next others)
    (noError : output.isError = false) :
    ∃ counters, next = { connection with state := { connection.state with
      database := connection.state.database.addColumn position (definedColumn table.shape.strict definition) .null,
      counters } } := by
  obtain ⟨resolved, after, -, resolution, -⟩ := runScriptStep_ran step
  have body := resolution
  simp only [resolveStatement_addColumn, ResolveState.withCatalog_eq, Except.map] at body
  split at body
  · cases body
  · rename_i pair bodyOk
    obtain ⟨resolvedBody, catalog⟩ := pair
    cases body
    rcases addColumn_resolution_cases plain admitted found bodyOk with ⟨error, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [runScriptStep_prepareError_eq resolution] at step
      cases step; cases noError
    · have constantDefault : (definedColumn table.shape.strict definition).nonConstantDefault = false := by
        exact (definedColumn_defaults _ _).1
      have read : readDefaultValue (definedColumn table.shape.strict definition) = .ok .null :=
        (definedColumn_defaults _ _).2
      rw [runScriptStep_addColumn_eq resolution] at step
      simp only [(definedColumn_fields _ _).2, constantDefault, read, present, Except.toOption, Option.isSome_some, Bool.or_true, ite_true, Bool.false_eq_true, ite_false] at step
      repeat' split at step
      all_goals cases step
      all_goals first | contradiction | exact ⟨_, rfl⟩

end Belay.Sqlite.Model
