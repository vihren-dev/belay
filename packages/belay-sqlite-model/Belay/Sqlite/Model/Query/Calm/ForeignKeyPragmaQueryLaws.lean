module

public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Calm.PragmaRun
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Forms.ExprAnyLaws
import Belay.Sqlite.Model.Resolution.Ddl.ForeignKeyPrepareLaws
import Belay.Sqlite.Model.Query.Eval.PragmaAndEachSourceLaws
import Belay.Sqlite.Model.Forms.PragmaWidthLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The foreign-key pragma reads only columns, so no expression fails or reads external state. -/
theorem keyCheckQuery_calm (table : Option Nat) : (keyCheckQuery table).Calm := by
  intro expression member
  simp only [keyCheckQuery_expressions, List.mem_cons, List.not_mem_nil, or_false] at member
  have column (i : Nat) : (Resolved.Expr.column i).Calm := by
    have step (test : Resolved.Expr → Bool) := Resolved.Expr.any_step test (.column i)
    refine ⟨?_, ?_, fun kind => ?_⟩
    · rw [step]
      exact Resolved.Expr.isFallibleCall_step (.column i)
    · rw [step]
      exact Resolved.Expr.readsClockHere_step (.column i)
    · rw [step]
      exact Resolved.Expr.readsCounterHere_step kind (.column i)
  rcases member with rfl | rfl | rfl | rfl <;> exact column _

/-- For any context, database and table choice, the single pragma source
returns the supplied rows without a fault. Apply {name}`Resolved.Query.source_pragma`
and use the four-column width of the foreign key check. -/
theorem keyCheckQuery_source (context : Resolved.EvalContext) (database : Database)
    (table : Option Nat) (rows : List (List Value))
    (found : (Resolved.PragmaRows.foreignKeyCheck table).rowsOn database = some rows) :
    (pragmaQuery (.foreignKeyCheck table) foreignKeyCheckNames).source context database =
      some { rows, width := 4, fault := .none } := by
  rw [Resolved.Query.source_pragma context database _ _ _ _ (pragmaQuery_sources _ _) found,
    Resolved.PragmaRows.width_foreignKeyCheck]

end Belay.Sqlite.Model
