module

public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.KeyReadLaws
import Belay.Sqlite.Model.Mutation.Writes.KeysUniqueFrameLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertKeyLaws
import all Belay.Sqlite.Model.Execution.Claims.EffectSatisfiesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.PlainCounts
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.State.KeyRun
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The theorem of the atom "keys unique" (ADR 0022, D3, slice 2) for an INSERT with
{lit}`ON CONFLICT` clauses or a conflict algorithm (upsert) without the row engine: INSERT OR
IGNORE, OR REPLACE, ON CONFLICT DO NOTHING and DO UPDATE. Each row either keeps the table or
stores a table that passed {lit}`LiteralData.checkedRow`, so every table that the rows reach
keeps the atom, also the table before a failed row, which a FAIL failure keeps. -/

namespace Belay.Sqlite.Model
/-- For every clock value, counters, parameter list, INSERT with {lit}`ON CONFLICT` clauses or a conflict
algorithm without foreign key rules and trigger programs ({lean}`(none : Option Resolved.WriteRules)`),
and database: if the database satisfies {name}`Database.KeysUnique`, the database of the effect of
{name}`runStatement` satisfies it too, on success and on every error, which is more than
{name}`Effect.Satisfies` for {name}`Database.KeysUnique` asks. It assumes nothing about the support check. Proof sketch: the
statement stores the table of {name}`LiteralData.upsertSummary` at the target, which satisfies
the atom ({name}`LiteralData.upsertSummary_keysUnique`), with {name}`Database.KeysUnique.setRows`. -/
theorem runStatement_upsert_keysUnique (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat)
    (rows : List (List Resolved.Cell)) (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query) {database : Database}
    (unique : database.KeysUnique) :
    (effectDatabase (runStatement clock counters parameters
      (.upsert target rows clauses returning algorithm subqueries none) database).effect).KeysUnique := by
  simp only [runStatement, Option.map_none, StatementRun.withKeys]
  split
  · exact unique
  · rename_i table found
    have summary := LiteralData.upsertSummary_keysUnique (Resolved.statementContext clock counters parameters database subqueries)
      (database.keys target table) (database.catalog.writePolicy target table.shape algorithm) clauses
      (Resolved.rowsAt (Resolved.statementContext clock counters parameters database subqueries) table.shape.columns rows)
      (by rw [Database.keys_eq]; exact (Database.EveryTable_iff _ _).mp unique target table found)
    dsimp only
    split
    · rename_i final written result
      rw [result] at summary
      exact unique.setRows found (summary.frame rfl fun _ member => by rwa [Database.keys_eq])
    · rename_i reason reached written result
      rw [result] at summary
      exact unique.setRows found (summary.frame rfl fun _ member => by rwa [Database.keys_eq])

end Belay.Sqlite.Model
