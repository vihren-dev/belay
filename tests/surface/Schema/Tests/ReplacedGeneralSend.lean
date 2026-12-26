import Belay

set_option doc.verso true

/-! The validity-free, two-way check of a one-statement send remains a trust witness. -/

namespace Belay.Sqlite.ReplacedGeneral
open Model

/-- Checking a statement with one successor requires the postcondition for
every concrete reply it permits. Proof sketch: the resolution witness rules out
additional successors and {name}`Sql.check_continued` ranges over replies. -/
theorem check_send_single_of_step {statement : Syntax.Statement} {values : List Value}
    {post : List Reply → ExecutionContext → Prop} {state : ExecutionContext}
    {actual : Output} {connection : Connection} {others : List StatementExecution}
    (step : runScriptStep runContext state.clock state.index state.connection statement values =
      .continued actual connection others)
    (single : ∀ resolved after, resolveStatement runContext state.connection.resolveState statement =
      .ok (resolved, after) → resolved.fromQuery = false) :
    (send ⟨[(statement, values)]⟩).check post state ↔
      ∀ reply, Reply.Allowed (runScriptPermits runContext state.clock state.index state.connection
        statement values) actual reply → post [reply] (state.next actual reply connection) := by
  obtain ⟨resolved, after, _, found, _⟩ := runScriptStep_execution_runs step
  obtain rfl := runScriptStep_others step found (single resolved after found)
  simp only [send, sendStatements, Sql.check_continued step, RunStep.executions,
    List.mem_singleton, forall_eq, Sql.map, Sql.check_pure]

#print axioms check_send_single_of_step

end Belay.Sqlite.ReplacedGeneral
