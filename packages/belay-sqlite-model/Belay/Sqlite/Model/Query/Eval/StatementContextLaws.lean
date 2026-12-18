module

import Belay.Sqlite.Model.Expressions.BoundContextLaws -- shake: keep (Verso reference to EvalContext.bound)
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext

public import Belay.Sqlite.Model.Expressions.EvalContextLaws
import Belay.Sqlite.Model.Query.Eval.SubqueryContextLaws

public section

set_option doc.verso true

/-! Statement contexts for calm queries with bound parameters. -/

namespace Belay.Sqlite.Model

/-- The context in which a calm query statement evaluates its query and its subqueries: the
clock value 0, no counter, the values bound to its parameters, and the runs of its subqueries over
the database ({name}`Resolved.statementContext`). Without subqueries it is the context of the values
({name}`Resolved.EvalContext.bound`). -/
abbrev Resolved.EvalContext.statement (parameters : List Value) (database : Database)
    (subqueries : List Resolved.Query) : Resolved.EvalContext :=
  Resolved.statementContext 0 {} parameters database subqueries

/-- For every clock value, counters, values, database, subqueries and optional initial database,
the values of the parameters of the statement's context ({name}`Resolved.statementContext`) are
the given values. Proof sketch: every depth of {name}`Resolved.subqueryContext` keeps them. -/
@[simp] theorem Resolved.statementContext_parameters (clock : Int) (counters : Counters) (parameters : List Value)
    (database : Database) (subqueries : List Resolved.Query) (initial : Option Database) :
    (Resolved.statementContext clock counters parameters database subqueries initial).parameters = parameters := by
  unfold Resolved.statementContext
  generalize subqueries.length = depth
  cases depth <;> rfl

open Resolved

/-- For every clock value, counters and parameters, the context of a statement without subqueries does
not depend on the outer row ({name}`EvalContext.RowFree`). Proof sketch: it is the plain context with
the counters and the parameters, which has the plain subqueries. -/
theorem statementContext_nil_rowFree (clock : Int) (counters : Counters) (parameters : List Value)
    (database : Database) : (statementContext clock counters parameters database []).RowFree := by
  rw [statementContext_nil]
  exact (EvalContext.plain_rowFree clock).withBindings _ _

end Belay.Sqlite.Model
