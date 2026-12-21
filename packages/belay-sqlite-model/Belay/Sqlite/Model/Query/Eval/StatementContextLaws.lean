module

public import Belay.Sqlite.Model.Expressions.ContextLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.PossibleSources

public section

set_option doc.verso true

/-! A statement without subqueries uses a plain context at depth zero. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- For every clock value, counters, list of values, database and optional initial database, the context of a
statement without subqueries is the plain context of the clock value with the counters and the values as its
parameters, whatever the initial database. Proof
sketch: an empty list gives depth 0, and {name}`subqueryContext` at depth 0 is that context by
definition. -/
@[simp] theorem statementContext_nil (clock : Int) (counters : Counters) (parameters : List Value) (database : Database)
    (initial : Option Database) :
    statementContext clock counters parameters database [] initial =
      { EvalContext.plain clock with parameters, counters } := by rfl

end Resolved

/-! Statement contexts for calm queries with bound parameters. -/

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

/-- Once a statement has found its source rows, evaluation runs on exactly those rows.
Proof sketch: replace the source lookup in the optional result by its successful value. -/
theorem Resolved.Query.runOn_of_source (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database) (source : Resolved.SourceRows)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial = some source) :
    query.runOn clock counters parameters database subqueries initial =
      some (source, query.run (Resolved.statementContext clock counters parameters database subqueries initial)
        source.rows) := by
  simp [Resolved.Query.runOn, found]

end Belay.Sqlite.Model
