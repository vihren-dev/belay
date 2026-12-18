module

public import Belay.Sqlite.Model.Execution.Dispatch.Step
public import Belay.Sqlite.Model.Mutation.Ddl.TableExtensionLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.SchemaOnly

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
    · exact DatabaseExtends.create database name table
    · exact DatabaseExtends.refl database
  | addColumn target column _ =>
    simp only [step]
    cases h : database.table target with
    | none => exact DatabaseExtends.refl database
    | some table =>
      simp only []
      split
      · exact DatabaseExtends.refl database
      split
      · split
        · exact DatabaseExtends.add database target table column .null h
        · exact DatabaseExtends.refl database
      · cases readDefaultValue column with
        | error _ => exact DatabaseExtends.refl database
        | ok value =>
          simp only []
          split
          · exact DatabaseExtends.refl database
          · split
            · exact DatabaseExtends.refl database
            · exact DatabaseExtends.add database target table column value h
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
  | insertSelect => exact DatabaseExtends.refl database
  | update => exact DatabaseExtends.refl database
  | delete => exact DatabaseExtends.refl database
  | prepareError _ => exact DatabaseExtends.refl database
  | setting _ => exact DatabaseExtends.refl database

end Belay.Sqlite.Model
