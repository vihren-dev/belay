module

public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
public import Belay.Sqlite.Model.Mutation.Writes.RowLocalAtomLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertConstraintLaws
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueUpsertLaws
import all Belay.Sqlite.Model.Execution.Dispatch.PlainCounts
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The theorem of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3, slice 3),
stated for every {lit}`RowLocalAtom`, for an INSERT with {lit}`ON CONFLICT` clauses or a conflict
algorithm (upsert) without the row engine. Each row either keeps the table or stores a table that
passed {lit}`LiteralData.checkedRow` and has the catalog entry of the table, so every table that
the rows reach has the atom, also the table before a failed row, which a FAIL failure keeps. It
follows {lit}`KeysUniqueUpsert`. -/

namespace Belay.Sqlite.Model
/-- For every atom, clock value, counters, parameter list, INSERT with {lit}`ON CONFLICT` clauses or a
conflict algorithm without foreign key rules and trigger programs
({lean}`(none : Option Resolved.WriteRules)`), and database: if the atom is a
{name}`RowLocalAtom` and every table of the database has it, every table of the database of the
effect of {name}`runStatement` has it, on success and on every error, which is more than
{name}`Effect.Satisfies` asks. It assumes nothing about the support check. Proof sketch: the
statement stores the table of {name}`LiteralData.upsertSummary` at the target, which has the atom
and the entry of the target ({name}`LiteralData.upsertSummary_rowLocal`), with
{name}`Database.EachTable.setRows`. -/
theorem runStatement_upsert_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (clock : Int)
    (counters : Counters) (parameters : List Value) (target : Nat) (rows : List (List Resolved.Cell))
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query) {database : Database}
    (every : database.EachTable atom) :
    (effectDatabase (runStatement clock counters parameters
      (.upsert target rows clauses returning algorithm subqueries none) database).effect).EachTable atom := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys]
  split
  · exact every
  · rename_i table found
    have summary := LiteralData.upsertSummary_rowLocal rowLocal
      (Resolved.statementContext clock counters parameters database subqueries)
      (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses
      (Resolved.rowsAt (Resolved.statementContext clock counters parameters database subqueries) table.shape.columns rows)
      ((Database.EveryTable_iff _ _).mp every target table found)
    dsimp only
    split
    · rename_i final written result
      rw [result] at summary
      obtain ⟨shape, holds⟩ := summary
      cases final
      subst shape
      exact every.setRows found holds
    · rename_i reason reached written result
      rw [result] at summary
      obtain ⟨shape, holds⟩ := summary
      cases reached
      subst shape
      exact every.setRows found holds

end Belay.Sqlite.Model
