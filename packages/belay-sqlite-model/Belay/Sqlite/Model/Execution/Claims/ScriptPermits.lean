module

import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.Clock
public import Belay.Sqlite.Model.Execution.State.Connection
import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws

public section

set_option doc.verso true

/-! The results that the meaning of a statement permits besides the raw output of its step (ADR
0035, D9 rule (p2)): {lit}`Resolved.Statement.MeaningPermits` for a resolved statement and
{lit}`runScriptPermits` for a step of a run ({name}`Belay.Sqlite.Model.runScriptStep`). They are
propositions that the laws of the run read. The run itself ({lit}`ScriptRun.lean`) does not read
them, so it does not import the meaning of a query block. -/

namespace Belay.Sqlite.Model

/-- For a query with an empty list of resolved subqueries, the root expressions contain no
subquery references ({name}`Resolved.Query.withoutExpressionSubqueries`). A query with a
nonempty list satisfies the condition for any root. Every nonquery statement satisfies it.
This condition excludes dangling expression indices. -/
def Resolved.Statement.ExpressionsLinked : Resolved.Statement → Prop
  | .query q subs => subs = [] → q.withoutExpressionSubqueries = true
  | .createTable .. | .addColumn .. | .createView .. | .createIndex .. | .createTrigger ..
  | .drop .. | .rewrite _ | .dropColumn .. | .begin | .commit | .rollback | .insert ..
  | .upsert .. | .insertSelect .. | .update .. | .delete .. | .prepareError _ | .setting .. =>
    True

/-- Whether the meaning of a resolved statement permits a result, at a clock value with the
counters of the connection, the values bound to its parameters and the database: for a query
statement, the meaning of its query ({name}`Resolved.Query.meaning`) in the context of the
statement ({name}`Resolved.statementContext`, with the counters that the statement reads) permits a
ranked result whose canonical form ({name}`Bags.Ranked.canon`) is {lit}`result`. For each other
statement it is false. Use {lean}`(none : Option Database)` for the initial database outside a
two-state observation. -/
def Resolved.Statement.MeaningPermits (statement : Resolved.Statement) (value : Int)
    (counters : Counters) (parameters : List Value) (database : Database)
    (result : Bags.Ranked (List Value)) (initial : Option Database := none) : Prop :=
  match statement with
  | .query selected nested => ∃ permitted, selected.meaning
      (Resolved.statementContext value (counters.view statement.counterReads) parameters database
        nested initial) database initial nested permitted ∧ permitted.canon = result
  | .createTable .. | .addColumn .. | .createView .. | .createIndex .. | .createTrigger ..
  | .drop .. | .rewrite _ | .dropColumn .. | .begin | .commit | .rollback | .insert ..
  | .upsert .. | .insertSelect .. | .update .. | .delete .. | .prepareError _ | .setting .. =>
    False

/-- The results that a step permits besides its raw output, as ADR 0035 D9 rule (p2) asks: a
program that reads the output continues with {name}`Output.rows` of each such result too. Only a
step whose output is {name}`Output.permitted` permits such results; another step permits none. For
a step whose output is {name}`Output.permitted`, the predicate holds for {lit}`result` exactly when
the resolved statement of the step ({name}`runScriptStepWith`) permits it by its meaning
({name}`Resolved.Statement.MeaningPermits`) at the clock value of the step, on the connection:
{lit}`result` is the canonical form of a result that the meaning permits. -/
def runScriptPermits (context : ResolveContext) (clock : Option Clock) (index : Nat)
    (connection : Connection) (statement : Syntax.Statement) (parameters : List Value)
    (result : Bags.Ranked (List Value)) : Prop :=
  match runScriptStep context clock index connection statement parameters with
  | .continued (.permitted _) _ _ =>
    runScriptStepWith (fun _ => False)
      (fun resolved _ value _ _ => resolved.MeaningPermits value connection.state.counters
        parameters connection.state.database result)
      context clock index connection statement parameters
  | .continued (.done _) _ _ | .continued (.rows _) _ _ | .continued (.error _) _ _
  | .continued (.oneOf _) _ _ | .continued (.unmodeled _) _ _ | .ended _ => False

end Belay.Sqlite.Model
