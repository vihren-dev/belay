module

import all Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
import Belay.Sqlite.Model.Mutation.Writes.InsertConsumerLaws
public import Belay.Sqlite.Model.Execution.Claims.FailingConstraints
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Mutation.Exec
import Belay.Sqlite.Model.Mutation.Writes.ConstraintMessageLaws
import Belay.Sqlite.Model.Mutation.Writes.InsertProductionLaws
import all Belay.Sqlite.Model.Execution.Claims.FailingConstraints
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The theorems of {name}`Belay.Sqlite.Model.failingConstraints`: for a write that can fire no
trigger and checks no foreign key, it names at least one constraint exactly when the statement
fails with a constraint error. -/

namespace Belay.Sqlite.Model

/-- The error of a failure of a query is no constraint error ({name}`ExecutionError.isConstraint`), so
a statement that ends with it names no constraint. Proof sketch: a case for each failure. -/
theorem SourceFailure.toError_not_constraint (failure : SourceFailure) : failure.toError.isConstraint = false := by
  rw [SourceFailure.toError_eq]
  cases failure <;> rfl

/-- For every clock value, counters, list of values, statement, database, error and database
{lit}`reached`, if

* the statement can fire no trigger and checks no foreign key
  ({name}`Resolved.Statement.writeRules` is none),
* {name}`runStatement` with the values fails with the error and {lit}`reached`, and
* the error is a constraint error ({name}`ExecutionError.isConstraint`),

then the candidates of {name}`failingConstraints` with the values are not empty. The formula is weaker than the
intent of the module: it does not say that the constraint that SQLite names is among the
candidates. The tests against the native {lit}`sqlite3` shell check that. Proof sketch: for INSERT, the
checked rows fail ({name}`LiteralData.insertFailure_isSome`); for an INSERT with clauses or
algorithms, the last row fails in {name}`LiteralData.upsertRow`
({name}`LiteralData.upsertSteps_error`, {name}`LiteralData.upsertRowFailure_isSome`); for
UPDATE, the table after it fails ({name}`Catalog.updateReport_ne_nil`); CREATE INDEX names its
index; every other statement fails with no constraint error. -/
theorem failingConstraints_ne_nil {clock : Int} {counters : Counters} {parameters : List Value} {statement : Resolved.Statement}
    {database : Database}
    {reason : ExecutionError} {reached : Database} (plain : statement.writeRules = none)
    (failed : (runStatement clock counters parameters statement database).effect = .error (reason, reached))
    (constraint : reason.isConstraint = true) :
    (failingConstraints clock counters parameters statement database).candidates ≠ [] := by
  unfold failingConstraints
  rw [failed]
  simp only [constraint, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases statement with
  | createTableAs target name shape flexible query subqueries =>
    rcases runStatement_createTableAs_cases (clock := clock) (counters := counters) (parameters := parameters)
        (database := database) (name := name) (shape := shape) (target := target) (flexible := flexible)
        (query := query) (subqueries := subqueries) (initial := none) (image := database) (images := none)
        (List.mem_cons.mpr (.inl failed.symm)) with ⟨_, eq, _⟩ | ⟨_, eq, _, reasons⟩
    · cases eq
    · cases eq; rcases reasons with rfl | rfl | rfl | rfl <;> simp [ExecutionError.isConstraint] at constraint
  | insert target rows returning subqueries rules =>
    cases plain
    simp only [runStatement] at failed ⊢
    cases found : database.table target with
    | none => simp [found] at failed; cases failed.1; simp [ExecutionError.isConstraint] at constraint
    | some table =>
      simp only [found, StatementRun.withKeys, Option.map_none, insertOutcome] at failed ⊢
      apply candidates_getD_ne_nil
      apply LiteralData.insertFailure_isSome
      rw [LiteralData.checkedPrefix_eq]
      split at failed
      · rename_i index aliasAt
        simp only [aliasAt]
        split at failed
        · injection failed with failed; injection failed with failed; subst failed
          simp [ExecutionError.isConstraint] at constraint
        · simp_all
      · rename_i noAlias
        simp only [noAlias]
        simp only [checkedWrite] at failed
        split at failed
        · simp at failed
        · simp_all
  | upsert target rows clauses returning algorithm subqueries rules =>
    cases plain
    simp only [runStatement] at failed ⊢
    cases found : database.table target with
    | none => simp [found] at failed; cases failed.1; simp [ExecutionError.isConstraint] at constraint
    | some table =>
      simp only [found, StatementRun.withKeys, Option.map_none] at failed ⊢
      split at failed
      · simp at failed
      · rename_i _ _ _ summary
        injection failed with failed; injection failed with failed; subst failed
        obtain ⟨step, last, stepError⟩ := LiteralData.upsertSteps_error summary
        simp only [last]
        apply candidates_getD_ne_nil
        exact LiteralData.upsertRowFailure_isSome stepError
          (by intro mismatch; subst mismatch; simp [ExecutionError.isConstraint] at constraint)
  | insertSelect target cells query clauses returning algorithm subqueries rules =>
    cases plain
    simp only [runStatement, insertSelectRun] at failed ⊢
    cases found : database.table target with
    | none => simp [found] at failed; cases failed.1; simp [ExecutionError.isConstraint] at constraint
    | some table =>
      simp only [found] at failed ⊢
      cases productions : (recordTransfer target cells query algorithm none database database table).productions query
          (Resolved.statementContext clock counters parameters database subqueries) database
          (!Resolved.Statement.collectsSource target query subqueries returning none) with
      | none => simp [productions] at failed; cases failed.1; simp [ExecutionError.isConstraint] at constraint
      | some list =>
        cases list with
        | nil => simp [productions] at failed; cases failed.1; simp [ExecutionError.isConstraint] at constraint
        | cons first others =>
          simp only [productions, insertSelectOutcome, LiteralData.insertStream_eq, StatementRun.withKeys, Option.map_none] at failed ⊢
          generalize Resolved.statementContext clock counters parameters database subqueries = context at *
          cases summary : LiteralData.upsertSummary table (LiteralData.upsertSteps context (database.keys target table)
              (database.catalog.writePolicy target table.shape algorithm) clauses table
              (insertSelectRows context table.shape.columns
                ((recordTransfer target cells query algorithm none database database table).cells cells) first.rows)) with
          | error pair =>
            obtain ⟨failedReason, failedReached, written⟩ := pair
            simp only [summary] at failed
            injection failed with failed; injection failed with failed; subst failed
            obtain ⟨step, last, stepError⟩ := LiteralData.upsertSteps_error summary
            simp only [last]
            apply candidates_getD_ne_nil
            exact LiteralData.upsertRowFailure_isSome stepError
              (by intro mismatch; subst mismatch; simp [ExecutionError.isConstraint] at constraint)
          | ok pair =>
            obtain ⟨result, written⟩ := pair
            simp only [summary] at failed
            cases source : first.failure with
            | none => simp [source] at failed
            | some sourceFailure =>
              simp only [source, Option.map_some] at failed
              injection failed with failed; injection failed with failed; subst failed
              simp [SourceFailure.toError_not_constraint] at constraint
  | update target assignments filter returning subqueries rules =>
    cases plain
    simp only [runStatement, updateOutcome] at failed ⊢
    cases found : database.table target with
    | none => simp [found] at failed; cases failed.1; simp [ExecutionError.isConstraint] at constraint
    | some table =>
      simp only [found, StatementRun.withKeys, Option.map_none] at failed ⊢
      split at failed
      · injection failed with failed; injection failed with failed; subst failed
        simp [ExecutionError.isConstraint] at constraint
      · simp only [checkedWrite] at failed
        split at failed
        · simp at failed
        · exact Catalog.updateReport_ne_nil (by assumption)
  | createIndex _ name index => simp
  | delete | drop | createTable | createView | createTrigger | addColumn | rewrite | dropColumn | begin | commit | rollback | prepareError | query
  | setting =>
    all_goals first
      | (cases plain; done)
      | (try simp only [Resolved.Statement.writeRules] at plain
         try subst plain
         simp only [runStatement, step, StatementRun.withKeys,
           dispatchedEffect, queryEffect] at failed
         repeat' split at failed
         all_goals (try injection failed with failed; try injection failed with failed; try subst failed)
         all_goals simp_all [ExecutionError.isConstraint])

end Belay.Sqlite.Model
