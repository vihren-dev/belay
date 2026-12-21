module

public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Calm.PragmaRun
public import Belay.Sqlite.Model.Query.Calm.IntegrityCheck
import all Belay.Sqlite.Model.Query.Calm.IntegrityCheck
public import Belay.Sqlite.Model.Query.Calm.TableBlocks
import all Belay.Sqlite.Model.Query.Calm.TableBlocks
import Belay.Sqlite.Model.Query.Calm.CheckFailuresLaws
import Belay.Sqlite.Model.Query.Calm.TableBlocksLaws

public section

set_option doc.verso true

/-! The success row of a check pragma and the tables it checks. -/

namespace Belay.Sqlite.Model

/-- A table check starts with no earlier rows and checks the full scan.
Proof sketch: Unfold the table check to expose its initial state. -/
theorem Table.checkFailures_eq (quick : Bool) (name : Identifier) (indexes : List CheckedIndex) (table : Table) :
    table.checkFailures quick name indexes = table.failuresFrom quick name indexes [] table.scanRows := by rfl

/-- The catalog supplies the table name and the checked indexes at its position.
Proof sketch: Expand the database check into the catalog lookup and table check. -/
theorem Database.tableFailures_eq (database : Database) (quick : Bool) (position : Nat) (table : Table) :
    database.tableFailures quick position table =
      let name := (database.catalog[position]?.map (·.name)).getD default
      table.checkFailures quick name (database.catalog.checkedIndexes position name table.shape) := by rfl

/-- For every database, quick flag, limit and table choice: the check pragma gives the one row
{lit}`ok` ({name}`Database.checkRows`) exactly when no table at the positions of the choice
fails ({name}`Database.checkPositions`). Proof sketch: with one failing table, the rows are
texts of failures, and no failure has the text {lit}`ok` ({name}`CheckFailure.text_ne_ok`). -/
theorem Database.checkRows_ok_iff (database : Database) (quick : Bool) (limit : Nat) (table : Option Nat) :
    database.checkRows quick limit table = some [[.text checkOk]] ↔
      ∀ position ∈ database.checkPositions table, ∀ found, database.table position = some found →
        database.tableFailures quick position found = [] := by
  rw [← Database.blocks_eq_nil]
  unfold Database.checkRows
  cases database.blocks (database.checkPositions table) (database.tableFailures quick) with
  | nil => simp
  | cons failures rest =>
    cases rest with
    | nil =>
      simp only [Option.some.injEq, reduceCtorEq, iff_false]
      intro rows
      have member : [Value.text checkOk] ∈ (failures.take (checkLimit limit)).map fun failure => [Value.text failure.text] := by
        rw [rows]
        exact List.mem_singleton_self _
      obtain ⟨failure, _, text⟩ := List.mem_map.mp member
      exact failure.text_ne_ok (by simpa using text)
    | cons _ _ => simp

/-- The result is ok exactly when there are no failures for tables at the
requested position or, for a database check, all catalog positions.
Proof sketch: Use the successful row check criterion and split on the optional table. -/
theorem Database.checkPragma_ok_iff (database : Database) (quick : Bool) (limit : Nat) (table : Option Nat) :
    (Resolved.PragmaRows.check quick limit table).rowsOn database = some [[.text checkOk]] ↔
      ∀ position ∈ (match table with
        | some index => [index]
        | none => List.range database.catalog.length), ∀ found, database.table position = some found →
          database.tableFailures quick position found = [] := by
  show database.checkRows quick limit table = _ ↔ _
  rw [Database.checkRows_ok_iff]
  cases table <;> rfl

end Belay.Sqlite.Model
