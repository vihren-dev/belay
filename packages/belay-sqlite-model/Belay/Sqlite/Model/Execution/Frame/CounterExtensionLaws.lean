module

import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Mutation.Ddl.TableExtensionLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.WorkConditionsLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.UpdateMutationLaws
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.SqlRunLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.SqlState

import Belay.Sqlite.Model.Mutation.Writes.AutomaticKeyLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws

public section

set_option doc.verso true

/-! This law bounds the database changes made by a primitive statement step. -/

namespace Belay.Sqlite.Model

/-- For every clock value, counters, list of values, database and statement that is not DROP (its
{name}`Resolved.Statement.kind` is not {name}`Resolved.Statement.Kind.drop`), the database of
the primitive {name}`step` effect ({name}`effectDatabase`) extends the input database. A DROP
removes tables, and a RENAME or a DROP COLUMN changes the names or the shape of tables (its kind is
{name}`Resolved.Statement.Kind.rewrite`), so the theorem says nothing about them. CREATE/ADD extend existing tables or retain
errors; other constructors return an unchanged error. This is a primitive schema
fact, not a preservation law for literal SQL writes. The proof follows the
primitive branches and table-update witnesses. -/
theorem step_extends (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement) (database : Database)
    (kept : statement.kind ≠ .drop) (unrenamed : statement.kind ≠ .rewrite) :
    DatabaseExtends database (effectDatabase (step clock counters parameters statement database)) := by
  cases statement with
  | drop _ _ => exact kept (Resolved.Statement.kind_drop _ _) |>.elim
  | rewrite _ => exact unrenamed (Resolved.Statement.kind_rewrite _) |>.elim
  | dropColumn _ _ _ => exact unrenamed (Resolved.Statement.kind_dropColumn _ _ _) |>.elim
  | createTable target name table =>
    simp only [step]
    split
    · simp only [Database.createTableWithSequence_eq, Database.createTable_eq]
      split
      · exact (DatabaseExtends.create database name table).trans (DatabaseExtends.create _ Catalog.sequenceName Catalog.sequenceTable)
      · exact DatabaseExtends.create database name table
    · exact DatabaseExtends.refl database
  | addColumn target column _ =>
    simp only [step, Database.addColumn_eq]
    cases h : database.table target with
    | none => exact DatabaseExtends.refl database
    | some table =>
      simp only []
      split
      · exact DatabaseExtends.refl database
      split
      · rename_i how _
        split
        · exact DatabaseExtends.refl database
        · exact DatabaseExtends.add database target table column (addedGeneratedValue how) h
      split
      · split
        · exact DatabaseExtends.add database target table column (fun _ => .null) h
        · exact DatabaseExtends.refl database
      · cases readDefaultValue column with
        | error _ => exact DatabaseExtends.refl database
        | ok value =>
          simp only []
          split
          · exact DatabaseExtends.refl database
          · split
            · exact DatabaseExtends.refl database
            · exact DatabaseExtends.add database target table column (fun _ => value) h
  | createIndex target name index =>
    simp only [step, Catalog.createIndex_eq]
    split
    · split
      · exact DatabaseExtends.refl database
      · split
        · exact DatabaseExtends.refl database
        · exact DatabaseExtends.append database _
    · exact DatabaseExtends.refl database
  | createView target name view =>
    simp only [step, Catalog.createView_eq]
    split
    · exact DatabaseExtends.append database _
    · exact DatabaseExtends.refl database
  | createTrigger target name trigger =>
    simp only [step, Catalog.createTrigger_eq]
    split
    · exact DatabaseExtends.append database _
    · exact DatabaseExtends.refl database
  | query query subqueries =>
    have same : effectDatabase (step clock counters parameters (.query query subqueries) database) = database := by
      simp only [step, dispatchedEffect, queryEffect]
      repeat' split
      all_goals rfl
    rw [same]
    exact DatabaseExtends.refl database
  | begin => exact DatabaseExtends.refl database
  | commit => exact DatabaseExtends.refl database
  | rollback => exact DatabaseExtends.refl database
  | insert => exact DatabaseExtends.refl database
  | upsert => exact DatabaseExtends.refl database
  | createTableAs | insertSelect => exact DatabaseExtends.refl database
  | update => exact DatabaseExtends.refl database
  | delete => exact DatabaseExtends.refl database
  | prepareError _ => exact DatabaseExtends.refl database
  | setting _ => exact DatabaseExtends.refl database

/-! Derived extension lemmas concern arbitrary initial rows, including duplicate
application values. They do not assume a fixed fixture or prove native refinement. -/

/-- For every script of statements with any values whose statements are only CREATE/ADD,
idle starting database and position, the computed SQL result extends the starting database. Invalid schema
attempts and later errors retain the successful prefix. This makes no claim for
data writes or transaction control. The proof inducts over the guarded schema
transitions and composes their table preservation witnesses. -/
theorem runSqlFrom_extends (guard : SchemaOnly (script.map (·.1))) :
    DatabaseExtends database (runSqlFrom position script { database := database }).database := by
  induction script generalizing database position with
  | nil => exact DatabaseExtends.refl database
  | cons entry rest ih =>
    obtain ⟨statement, parameters⟩ := entry
    have head : SchemaOnly [statement] := fun item member => by
      simp only [List.mem_singleton] at member
      subst item
      exact guard statement (by simp)
    have tail : SchemaOnly (rest.map (·.1)) := fun item member => guard item (by simp_all)
    have first := step_extends 0 {} parameters statement database (by rw [guard statement (by simp)]; decide)
      (by rw [guard statement (by simp)]; decide)
    cases h : step 0 {} parameters statement database with
    | error failure => simpa [runSqlFrom, advance_schemaOnly head, h, Outcome.database] using DatabaseExtends.refl database
    | ok result =>
      simp only [h, effectDatabase] at first
      simpa [runSqlFrom, advance_schemaOnly head, h] using first.trans (ih tail (database := result))

/-- For every script of statements with any values whose statements are schema-only, and every
starting database, {name}`runSql` preserves
all existing tables, rows and old fields, including failure prefixes. The guard
excludes writes and transaction control. This is the idle, position-zero instance
of {name}`runSqlFrom_extends`; it does not claim native refinement. -/
theorem runSql_extends (guard : SchemaOnly (script.map (·.1))) (database : Database) :
    DatabaseExtends database (runSql script database).database :=
  runSqlFrom_extends guard

/-! The row-engine boundary for the global FK counter invariant. Successful and FAIL writes
publish their rows only at counter zero; the SQL run restores input or snapshot rows for other
failures. Nested bookkeeping leaves both the rows and the FK counter unchanged. -/

/-- For every input with valid selected row references and row-engine result whose success
or FAIL state has the counter bound, {name}`keyRun` satisfies the row-reference fact on every
database that SQL can retain from its effect. Other error carriers impose no requirement.
Proof sketch: published success and FAIL states have counter zero; a raw error can carry
FAIL as its reason, but its database is the input. Rollback restores a separately checked
snapshot in the SQL run rather than retaining the raw rollback carrier. -/
theorem keyRun_rowReferences {input : Database}
    (inputHolds : input.RowReferencesHold input.catalog.foreignKeyMapping) (target : Nat) (plain : Bool)
    {result : Except KeyStop KeyState}
    (bound : ResultHolds (KeyState.CounterBound input.catalog) (KeyStop.CounterBound input.catalog) result) :
    (keyRun input target plain result).effect.Satisfies
      (fun database => database.RowReferencesHold database.catalog.foreignKeyMapping) := by
  intro database kept
  cases result with
  | error stop =>
    cases stop with
    | undescribed => simp [keyRun] at kept
    | error reason state =>
      simp only [keyRun, reduceCtorEq, Except.error.injEq, Prod.mk.injEq, false_or] at kept
      exact kept.2 ▸ inputHolds
    | stopped algorithm state =>
      cases algorithm with
      | rollback => simp [keyRun] at kept
      | fail =>
        simp only [keyRun] at kept
        split at kept
        · simp at kept
        · rename_i zero
          simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at zero
          simp only [Except.error.injEq, Prod.mk.injEq, true_and, reduceCtorEq, false_or] at kept
          subst database
          rw [ResultHolds.error_iff, KeyStop.counterBound_fail_iff] at bound
          simpa only [KeyState.database_catalog] using bound.zero zero
  | ok state =>
    simp only [keyRun] at kept
    split at kept
    · simp at kept
    · rename_i zero
      simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at zero
      simp only [Except.ok.injEq, reduceCtorEq, or_false] at kept
      subst database
      rw [ResultHolds.ok_iff] at bound
      simpa only [KeyState.database_catalog] using bound.zero zero

/-- For an admitted input with unique keys and valid selected row references, enforced
row execution preserves row references in each success or partial FAIL database retained
by the effect. It requires schema comparisons, safe generated programs/actions, a BEFORE
target frame at every fuel and safe raw work. Other error carriers impose nothing here;
SQL restoration of input or snapshot databases is a separate run obligation.
Proof sketch: initialize the counter bound at zero, apply the actual fuel induction, and
use the publication rule that success and FAIL states have counter zero. -/
theorem rowsKeys_rowReferences {profile : Profile} (rules : Resolved.WriteRules) (clock : Int) (target : Nat)
    (work : RowWork) {database : Database} (ready : Database.ForeignKeyReady profile database)
    (references : database.RowReferencesHold database.catalog.foreignKeyMapping)
    (enforced : rules.keys = true)
    (facts : database.catalog.ForeignKeyComparisons)
    (programSafe : ProgramsForeignKeySafe database.catalog rules.programs)
    (actionSafe : ActionsForeignKeySafe database.catalog)
    (before : ∀ fuel, (NestedRun.credited (runRows database.catalog database.catalog.foreignKeyLinks fuel)).BeforeUpdateFrame profile database.catalog rules.programs)
    (safe : work.ForeignKeySafe database.catalog) (plain : Bool) (algorithm : Option ConflictAlgorithm) :
    (rowsKeys rules clock target work database plain algorithm).effect.Satisfies
      (fun result => result.RowReferencesHold result.catalog.foreignKeyMapping) := by
  unfold rowsKeys
  apply keyRun_rowReferences references target plain
  refine automaticWork_keeps (by trivial) ?_ ?_
  · intro mark
    have result := (runRows_foreignKeyKeeps profile database.catalog rules.programs facts programSafe actionSafe before
      (rules.depth + 1)).apply (rules.frame clock algorithm) work {rows := database.rows, mark, slot := (rules.frame clock algorithm).slot} rfl safe
      ⟨⟨KeyState.holds_of_rows rfl rfl (KeyState.holds_start ready), rfl⟩,
        KeyState.CounterBound.of_rows_counter rfl rfl (KeyState.CounterBound.start references)⟩
    simpa only [Resolved.WriteRules.links, enforced, ite_true] using
      result.imp (fun _ good => good.2) (fun _ good => good.2)
  · intro state position table rows bound _ _ _ outside
    have same := (state.database database.catalog).foreignKeyViolations_setRows_outside position rows
      (by simpa only [KeyState.database_catalog] using outside)
    rw [Database.setRows_eq] at same
    unfold KeyState.CounterBound at *
    change (({catalog := database.catalog, rows := state.rows.set position rows} : Database).foreignKeyViolations : Int) ≤ state.counter
    rw [show ({catalog := database.catalog, rows := state.rows.set position rows} : Database).foreignKeyViolations =
      (state.database database.catalog).foreignKeyViolations from same]
    exact bound

end Belay.Sqlite.Model
