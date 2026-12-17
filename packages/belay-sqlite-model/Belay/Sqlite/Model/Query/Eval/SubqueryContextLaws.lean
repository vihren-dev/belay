module

public import Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext

public section

set_option doc.verso true

/-! A statement without subqueries uses a plain context at depth zero. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every clock value, counters, list of values, database and optional initial database, the context of a
statement without subqueries is the plain context of the clock value with the counters and the values as its
parameters, whatever the initial database. Proof
sketch: an empty list gives depth 0, and {name}`subqueryContext` at depth 0 is that context by
definition. -/
@[simp] theorem statementContext_nil (clock : Int) (counters : Counters) (parameters : List Value) (database : Database)
    (initial : Option Database) :
    statementContext clock counters parameters database [] initial =
      { EvalContext.plain clock with parameters, counters } := by rfl

end Belay.Sqlite.Model.Resolved
