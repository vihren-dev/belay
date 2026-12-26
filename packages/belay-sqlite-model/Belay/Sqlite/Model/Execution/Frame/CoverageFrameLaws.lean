module

import all Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptOutcomeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SuccessfulScriptEffectsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public import Belay.Sqlite.Model.Execution.Dispatch.CoverageLaws
public import Belay.Sqlite.Model.Execution.Frame.SchemaTablePathLaws
import all Belay.Sqlite.Model.Execution.Dispatch.Coverage
import all Belay.Sqlite.Model.Execution.Dispatch.ExecutionEffectsLaws
import all Belay.Sqlite.Model.Execution.Frame.SchemaTablePathLaws
public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For any context, optional clock, index, connection, statement and
bindings, each member of {name}`partialExecutions` has one of two origins.

* {name}`resolveStatement` gives a rule-free {name}`Resolved.Statement.insertSelect`
  and a subsequent resolution state. The target has a table in the current
  database. For some clock reading and production attempt,
  {name}`insertOrderAttempt` on this table and database, with
  {name}`StatementExecution.traceAlternative` at that state and reading,
  returns a successful trace whose execution is the member.
* {name}`resolveStatement` gives a {name}`Resolved.Statement.createTableAs`
  and a subsequent resolution state. For some clock reading and some
  effect of {name}`runStatement` on the current database with the counters
  read by this statement, {name}`StatementExecution.traceAlternative` at
  that state and reading with this effect and default alternative fields
  returns a successful trace whose execution is the member.

An empty list requires no witnesses. Proof sketch: recover the resolved
statement and trace from the filtered attempts. Invert the map over
source productions or the map over modeled effects. -/
theorem partialExecutions_origin {ctx : ResolveContext} {clock : Option Clock} {index : Nat}
    {c : Connection} {statement : Syntax.Statement} {args : List Value} {found : StatementExecution}
    (member : found ∈ partialExecutions ctx clock index c statement args) :
    (∃ target cells query clauses returning algorithm subqueries after value table production traced,
      resolveStatement ctx c.resolveState statement =
        .ok (.insertSelect target cells query clauses returning algorithm subqueries none, after) ∧
      c.state.database.table target = some table ∧
      insertOrderAttempt c.state.database
        (fun s => StatementExecution.traceAlternative index args c s after value)
        args c value target cells query clauses returning algorithm subqueries
        table production = .ok traced ∧ found = traced.execution) ∨
    (∃ target name shape flexible query subs after value effect traced,
      let stmt := Resolved.Statement.createTableAs target name shape flexible query subs
      resolveStatement ctx c.resolveState statement = .ok (stmt, after) ∧
      effect ∈ (runStatement value (c.state.counters.view stmt.counterReads) args stmt c.state.database).effects ∧
      StatementExecution.traceAlternative index args c stmt after value { effect } = .ok traced ∧
      found = traced.execution) := by
  unfold partialExecutions runScriptStepWith at member
  repeat' first | contradiction | split at member | dsimp only at member
  obtain ⟨attempt, included, same⟩ := List.mem_filterMap.mp member
  cases attempt with
  | error => contradiction
  | ok traced =>
    unfold incompleteAttempts incompleteAttemptsWith at included
    split at included
    · dsimp only at included
      split at included
      · obtain ⟨source, _, ok⟩ := List.mem_map.mp included
        exact .inl ⟨_, _, _, _, _, _, _, _, _, _, _, traced, by assumption, by assumption, ok,
          (Option.some.inj same).symm⟩
      · contradiction
    · obtain ⟨effect, listed, ok⟩ := List.mem_map.mp included
      exact .inr ⟨_, _, _, _, _, _, _, _, effect, traced, by assumption,
        (List.mem_filter.mp listed).1, ok, (Option.some.inj same).symm⟩
    all_goals contradiction

/-- For every ordinary resolved statement, connection, resolution state,
value, alternative, index and parameters, an error-free execution of
{name}`StatementExecution.traceAlternative` with the correct resolution
state writes the successful effect and updates counters.
Proof sketch: recover the observed output and successor from the trace,
then apply {name}`successful_output_effect`. -/
theorem StatementExecution.traceAlternative_frame {index : Nat} {args : List Value}
    {conn : Connection} {stmt : Resolved.Statement} {after : ResolveState} {value : Int}
    {alt : StatementRun.Alternative} {found : StatementExecution.Traced}
    (ordinary : stmt.isControl = false) (state : after = conn.resolveState.after stmt)
    (trace : traceAlternative index args conn stmt after value alt = .ok found)
    (good : found.execution.output.isError = false) :
    ∃ db counters, alt.effect = .ok db ∧ found.execution.next =
      { conn with state := { conn.state with database := db, counters } } := by
  let transition := advanceRun index stmt conn.state alt.toRun
  have observed : found.execution.output = Output.ofStep value args stmt conn.state alt.toRun transition ∧
      found.execution.output.endsRun = false ∧
      found.execution.next = conn.afterStep after alt.toRun.counts transition := by
    unfold traceAlternative ofRun at trace
    dsimp only at trace
    unfold transition
    split at trace <;> cases trace <;> exact ⟨by symm; assumption, rfl, rfl⟩
  obtain ⟨db, effect, next⟩ := successful_output_effect value args index stmt conn.state alt.toRun
    ordinary (observed.1 ▸ good) (observed.1 ▸ observed.2.1)
  refine ⟨db, conn.state.counters.apply alt.toRun.counts, effect, ?_⟩
  rw [observed.2.2, state, ResolveState.after_of_isControl _ ordinary]
  unfold transition
  rw [next]
  rfl


/-- For any context, clock, step index, connection, statement and bindings,
a successful execution in {name}`partialExecutions` reaches its resolved
schema and keeps every table that the resolved statement promises to keep.
Proof sketch: identify the INSERT source order. The successful effect is
that of an upsert, so only rows of the target and counters can change. -/
theorem partialExecutions_frame {ctx : ResolveContext} {clock : Option Clock} {index : Nat}
    {c : Connection} {statement : Syntax.Statement} {args : List Value} {found : StatementExecution}
    {stmt : Resolved.Statement} {after : ResolveState}
    (resolution : resolveStatement ctx c.resolveState statement = .ok (stmt, after))
    (member : found ∈ partialExecutions ctx clock index c statement args)
    (good : found.output.isError = false) :
    found.next.resolveState = after ∧
    ∀ old p table, stmt.keeps c.resolveState.catalog old = some p →
      c.state.database.table old = some table → found.next.state.database.table p = some table := by
  rcases partialExecutions_origin member with
    ⟨target, cells, query, clauses, returning, algorithm, subs, after', value, table, production,
      traced, same, lookup, trace, rfl⟩ |
    ⟨target, name, shape, flexible, query, subs, after', value, effect, traced, same, listed, trace, rfl⟩
  case inr =>
    cases resolution.symm.trans same
    have state := (resolveStatement_certificate ctx _ _ _ _ resolution).after
    obtain ⟨db, counters, result, next⟩ :=
      StatementExecution.traceAlternative_frame (by rw [Resolved.Statement.isControl_eq]) state trace good
    change effect = .ok db at result
    rw [result] at listed
    have frame := runStatement_createTableAs_success listed
    rw [next]
    constructor
    · rw [state, ResolveState.after_of_isControl _ (by rw [Resolved.Statement.isControl_eq])]
      simp [Connection.resolveState, frame.1, Resolved.Statement.applyCatalog_eq]
    · intro old p original kept present
      simp only [Resolved.Statement.keeps, Option.some.injEq] at kept
      subst p
      exact frame.2 old original present
  cases resolution.symm.trans same
  have state := (resolveStatement_certificate ctx _ _ _ _ resolution).after
  cases production with
  | none => contradiction
  | some source =>
    simp only [insertOrderAttempt] at trace
    split at trace
    · obtain ⟨db, counters, effect, next⟩ :=
        StatementExecution.traceAlternative_frame (by rw [Resolved.Statement.isControl_eq]) state trace good
      let reads := (Resolved.Statement.insertSelect target cells query clauses returning algorithm subs none).counterReads
      rcases insertSelectOutcome_cases (sourceImage := c.state.database) value (c.state.counters.view reads)
        args target ((recordTransfer target cells query algorithm none c.state.database c.state.database table).cells cells) clauses returning algorithm subs c.state.database table lookup subs.isEmpty source with
        ⟨reason, failed⟩ | ⟨literals, written, _⟩
      · exact absurd (failed.symm.trans effect) (by simp)
      obtain ⟨rows, rfl⟩ := runStatement_upsert_ok_setRows value _ args target literals clauses returning
        algorithm subs c.state.database db (written.symm.trans effect)
      rw [next]
      constructor
      · rw [state, ResolveState.after_of_isControl _ (by rw [Resolved.Statement.isControl_eq])]
        simp [Connection.resolveState, Database.setRows_catalog, Resolved.Statement.applyCatalog_eq]
      · intro old p original kept present
        simp only [Resolved.Statement.keeps] at kept
        split at kept <;> try contradiction
        rename_i distinct
        cases kept
        exact (Database.table_setRows_other _ rows distinct).trans present
    · contradiction

end Belay.Sqlite.Model
