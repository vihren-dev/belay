module

public import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
public import Belay.Sqlite.Model.Query.Eval.PossibleOn
public import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Query.Eval.TwoStateResultsLaws
import Belay.Sqlite.Model.Query.Steps.NestedAgreementLaws
import Belay.Sqlite.Model.Resolution.Select.TwoStateStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! Proves that unused initial database state does not affect statement results. -/

namespace Belay.Sqlite.Model

/-- For every clock value, counters, values, statement, database and two optional initial databases,
a statement with no source in the initial database has the same run whichever initial database is given
({name}`runStatement`). Proof sketch: a query runs by {name}`Resolved.Query.runOn_initial_irrelevant`; every other
statement does not use the initial database. -/
theorem runStatement_initial_irrelevant (clock : Int) (counters : Counters) (parameters : List Value)
    (statement : Resolved.Statement) (database : Database) (first second : Option Database)
    (plain : statement.readsInitial = false) :
    runStatement clock counters parameters statement database first =
      runStatement clock counters parameters statement database second := by
  cases statement
  case query query subqueries =>
    obtain ⟨own, nested⟩ := Resolved.Statement.readsInitial_query plain
    simp only [runStatement, query.described_initial_irrelevant clock counters parameters database
      subqueries first second own nested, Resolved.Query.runOn_initial_irrelevant query
      clock counters parameters database
      subqueries first second own nested, Resolved.statementContext_agrees clock counters parameters
        database
      database subqueries first second fun other member =>
        Resolved.Query.Agrees.of_noInitial database first second other (nested other member),
      query.nestedAnswer_agrees subqueries _
        (Resolved.Query.Agrees.of_noInitial database first second query own)
        (fun other h => Resolved.Query.Agrees.of_noInitial database first second other (nested other
          h))]
  all_goals rfl

end Belay.Sqlite.Model
