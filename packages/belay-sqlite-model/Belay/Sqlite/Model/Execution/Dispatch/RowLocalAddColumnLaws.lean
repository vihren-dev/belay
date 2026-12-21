module

public import Belay.Sqlite.Model.Execution.Dispatch.Step
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumn
public import Belay.Sqlite.Model.Mutation.Ddl.AddColumnConditionsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueAddColumnLaws
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.State.Outcome

public section

set_option doc.verso true

/-! The laws of ADD COLUMN for the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3,
slice 3). ADD COLUMN appends a cell to each row of its table ({lit}`Database.addColumn`). The step
fails for a NOT NULL column with a NULL default and for a row that fails a CHECK of the new column
on a table with rows, and the cell is the stored default ({lit}`AddedCell`). The task file of the
slice gives a counterexample for each condition below. {lit}`RowLocalAddColumnTheorems` proves the
three atoms from these laws. -/

namespace Belay.Sqlite.Model

/-- For every clock value, counters, parameter list, target, column and database: the database of the effect
of {name}`step` for ADD COLUMN is the database, or it is {name}`Database.addColumn` with a value at
a target that holds a table, and the value is an added cell of the table ({name}`AddedCell`).
Proof sketch: case analysis of the steps of {name}`step`; a default that reads the clock succeeds
only on a table without rows, and the other successes passed the three checks.
It holds for either value of the flag {lit}`refuses`: a refused addition keeps the database. -/
theorem step_addColumn_cases (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat) (column : CatalogColumn) (refuses : Bool)
    (database : Database) :
    effectDatabase (step clock counters parameters (.addColumn target column refuses) database) = database ∨
      ∃ table value, database.table target = some table ∧ AddedCell table column value ∧
        effectDatabase (step clock counters parameters (.addColumn target column refuses) database) =
          database.addColumn target column value := by
  cases found : database.table target with
  | none => left; simp [step, found, effectDatabase]
  | some table =>
    simp only [step, found]
    split
    · left; simp [effectDatabase]
    split
    · split
      · right
        rename_i empty
        exact ⟨table, .null, rfl, (addedCell_iff _ _ _).mpr <| .inl (by simpa using empty), rfl⟩
      · left; simp [effectDatabase]
    · split
      · left; simp [effectDatabase]
      · rename_i value read
        split
        · left; simp [effectDatabase]
        · split
          · left; simp [effectDatabase]
          · rename_i nullDefault failing
            right
            by_cases empty : table.rows = []
            · exact ⟨table, value, rfl, (addedCell_iff _ _ _).mpr <| .inl empty, rfl⟩
            refine ⟨table, value, rfl, (addedCell_iff _ _ _).mpr <| .inr ⟨read, fun flagged same => nullDefault ?_, ?_⟩, rfl⟩
            · simp [flagged, same, empty]
            · intro row member check inChecks
              simp at failing
              exact failing row member check inChecks

end Belay.Sqlite.Model
