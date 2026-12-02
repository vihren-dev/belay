import Belay.Sqlite.Programs.Scripts.RunResultSteps
import Belay.Sqlite.Programs.Claims.Queries
import Belay.Sqlite.Programs.Reasoning.ExecutionSpecifications

set_option doc.verso true

/-! The successful-result bridge of a SELECT (ADR 0027, D2): for a script of one SELECT, the
observation {lit}`returnsResult` of a run is the claim {lit}`Sql.check` that every branch returns a
successful result with the property. Both read the same step. A SELECT step that continues the run
gives rows, an error, a choice of at least two results or a permitted result
({name}`Belay.Sqlite.Model.runScriptStep_select_output`). A ready permitted step admits its
sample. The universal claim therefore covers both the raw
observation and each branch selected from the statement meaning. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every script that is one SELECT ({name}`Script.isSelect`), the statements of the script are one
SELECT statement with its values. Proof sketch: the definition of {name}`Script.isSelect` and
{name}`Model.Syntax.Statement.select_of_asQuery`. -/
theorem Script.select_shape {script : Script} (select : script.isSelect = true) :
    ∃ values columns source joins filter groupBy orderBy limit offset subqueries having distinct compound,
      script.statements = [(.select columns source joins filter groupBy orderBy limit offset subqueries having
        distinct compound, values)] := by
  unfold Script.isSelect at select
  split at select
  · rename_i statement values same
    obtain ⟨columns, source, joins, filter, groupBy, orderBy, limit, offset, subqueries, having, distinct, compound, rfl⟩ :=
      Model.Syntax.Statement.select_of_asQuery select
    exact ⟨values, columns, source, joins, filter, groupBy, orderBy, limit, offset, subqueries, having, distinct, compound, same⟩
  all_goals simp at select

/-- If every result satisfies the row property and the predicate admits the sample of a
permitted output, each selected output gives a successful sample list with that property.
Proof sketch: inspect the raw output, then the listed and permitted branches. -/
theorem OutputChoice.forall_queryResult_of_returnsResult {permits : Bags.Ranked (List Value) → Prop}
    {actual : Output} (sample : ∀ r, actual = .permitted r → permits r)
    (property : List (List Value) → Prop)
    (returns : actual.returnsResult permits fun result => property (sampleRows result)) :
    ∀ selected, OutputChoice permits actual selected →
      match queryResult selected with | .ok rows => property rows | .error _ => False := by
  rintro selected (rfl | choice)
  · cases selected with
    | rows found => exact returns
    | oneOf results =>
      cases results with
      | nil => exact (returns.1 rfl).elim
      | cons first _ => exact returns.2 first List.mem_cons_self
    | permitted r => exact returns r (sample r rfl)
    | done _ | error _ | unmodeled _ => exact returns.elim
  · cases actual with
    | oneOf results =>
      obtain ⟨rows, member, rfl⟩ := choice
      exact returns.2 rows member
    | permitted _ =>
      obtain ⟨r, admits, rfl⟩ := choice
      exact returns r admits
    | done _ | rows _ | error _ | unmodeled _ => exact choice.elim

/-- For rows, an error, a nonempty choice or a permitted output whose meaning admits the
sample, every selected observation gives a successful sample list with the property exactly
when every ranked result has that sample-list property. Proof sketch: select each result
in turn. In the reverse direction use {name}`OutputChoice.forall_queryResult_of_returnsResult`. -/
theorem OutputChoice.forall_queryResult_iff {permits : Bags.Ranked (List Value) → Prop}
    {actual : Output}
    (shape : (∃ rows, actual = .rows rows) ∨ (∃ code, actual = .error code) ∨
      (∃ first rest, actual = .oneOf (first :: rest)) ∨ ∃ r, actual = .permitted r ∧ permits r)
    (property : List (List Value) → Prop) :
    (∀ selected, OutputChoice permits actual selected →
      match queryResult selected with | .ok rows => property rows | .error _ => False) ↔
      actual.returnsResult permits fun result => property (sampleRows result) := by
  constructor
  · intro each
    rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨first, rest, rfl⟩ | ⟨_, rfl, _⟩
    · exact each _ (.actual _)
    · exact each _ (.actual _)
    · exact ⟨List.cons_ne_nil _ _, fun r member => each _ (.rows member)⟩
    · exact fun r admits => each (.rows r) (.inr ⟨r, admits, rfl⟩)
  · apply OutputChoice.forall_queryResult_of_returnsResult
    rintro r rfl
    simpa using shape

/-- For every script of one SELECT and every context and property {lit}`Q` of a list of rows: the
program {name}`query` of the script checks the post "a successful list of rows with {lit}`Q`" at the
context exactly when the output of the step of the statement at the context returns a ranked result
whose rows in the order of its sample ({name}`sampleRows`) have {lit}`Q`
({name}`Output.returnsResult`). A step that ends the run gives {name}`Output.unmodeled`,
which returns nothing, and fails the check. Proof sketch: {name}`check_query` reads the step; a
SELECT has one execution ({name}`runScriptStep_select_keeps`), and its output has one of the
shapes of {name}`runScriptStep_select_output`. The meaning admits the sample, so
{name}`OutputChoice.forall_queryResult_iff` applies. -/
theorem check_query_returnsResult_iff {script : Script} {one : script.statements.length = 1}
    (select : script.isSelect = true) (property : List (List Value) → Prop)
    (state : ExecutionContext) :
    (query script one).check (fun result _ => match result with | .ok rows => property rows | .error _ => False) state ↔
      (runScriptStep runContext state.clock state.index state.connection (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
        (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2).output.returnsResult
          (runScriptPermits runContext state.clock state.index state.connection
            (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
            (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2)
                fun result => property (sampleRows result) := by
  obtain ⟨values, columns, source, joins, filter, groupBy, orderBy, limit, offset, subqueries, having, distinct, compound,
    same⟩ := Script.select_shape select
  obtain rfl : script = ⟨[(.select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound,
      values)]⟩ := by cases script; simp_all
  rw [check_query]
  simp only [List.getElem_cons_zero]
  cases step : runScriptStep runContext state.clock state.index state.connection
      (.select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound) values with
  | ended reason => simp [RunStep.output, Output.returnsResult]
  | continued actual next others =>
    obtain ⟨rfl, rfl⟩ := runScriptStep_select_keeps step
    simp only [RunStep.output, RunStep.executions, List.mem_singleton, forall_eq]
    apply OutputChoice.forall_queryResult_iff
    rcases runScriptStep_select_output step with rows | error | ⟨a, b, rest, rfl⟩ | ⟨r, rfl⟩
    · exact .inl rows
    · exact .inr (.inl error)
    · exact .inr (.inr (.inl ⟨a, b :: rest, rfl⟩))
    · exact .inr (.inr (.inr ⟨r, rfl, runScriptPermits_of_output (by rw [step]; rfl)⟩))

/-- For every script of one SELECT and every context and property {lit}`Q` of a result: the program
{name}`send` of the script checks the post "the one output returns a result with {lit}`Q`" at the
context exactly when the output of the step of the statement returns a result with {lit}`Q`. Each
output that may be selected returns such a result when the output of the step does, because a
choice of results returns one only when each of them has {lit}`Q`. Proof sketch:
{name}`Sql.check_stopped` and {name}`Sql.check_continued` for the step; a SELECT has one execution
({name}`runScriptStep_select_keeps`); the raw output and its concrete choices. -/
theorem check_send_returnsResult_iff {script : Script} (select : script.isSelect = true)
    (property : Bags.Ranked (List Value) → Prop) (state : ExecutionContext) :
    (send script).check (fun outputs _ => match outputs with
      | [output] => output.returnsResult
          ((send script).firstPermits state.clock state.index state.connection) property
      | [] | _ :: _ :: _ => False) state ↔
      (runScriptStep runContext state.clock state.index state.connection
        (script.statements[0]'(by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, same⟩ := Script.select_shape select; simp [same])).1
        (script.statements[0]'(by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, same⟩ := Script.select_shape select
          simp [same])).2).output.returnsResult
          ((send script).firstPermits state.clock state.index state.connection) property := by
  obtain ⟨values, columns, source, joins, filter, groupBy, orderBy, limit, offset, subqueries, having, distinct, compound,
    same⟩ := Script.select_shape select
  obtain rfl : script = ⟨[(.select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound,
      values)]⟩ := by cases script; simp_all
  simp only [List.getElem_cons_zero]
  unfold send
  simp only [sendStatements, Sql.firstPermits]
  cases step : runScriptStep runContext state.clock state.index state.connection
      (.select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound) values with
  | ended reason => simp [Sql.check_stopped step, RunStep.output, Output.returnsResult]
  | continued actual next others =>
    obtain ⟨rfl, rfl⟩ := runScriptStep_select_keeps step
    rw [Sql.check_continued step]
    simp only [RunStep.output, RunStep.executions, List.mem_singleton, forall_eq, Sql.check_map, Sql.check_pure]
    constructor
    · exact fun each => each _ (OutputChoice.actual _)
    · rintro holds selected (rfl | choice)
      · exact holds
      · cases actual with
        | oneOf results =>
          obtain ⟨rows, member, rfl⟩ := choice
          exact holds.2 rows member
        | permitted _ =>
          obtain ⟨r, admits, rfl⟩ := choice
          exact holds r admits
        | rows _ | done _ | error _ | unmodeled _ => exact choice.elim

/-- For every script of one SELECT, database, environment and property {lit}`Q` of a list of rows
(the successful-result bridge of ADR 0027, D2): the run of the program {name}`query` of the script
returns a ranked result whose rows in the order of its sample ({name}`sampleRows`) have {lit}`Q`
exactly when the program checks the post "a successful list of rows with {lit}`Q`" from the new
connection of the environment ({name}`ExecutionContext.initial`). The program reads the rows of a
result in the order of its sample, so both sides say nothing about the other orders of a tie group.
An error, which {name}`query` gives as {lit}`.error code`, satisfies neither side. Proof
sketch: {name}`Run.query_returnsResult_iff` and {name}`check_query_returnsResult_iff` read the
same step. -/
theorem Run.returnsResult_query_iff {script : Script} {one : script.statements.length = 1}
    (select : script.isSelect = true) (db : Database) (env : Env)
    (property : List (List Value) → Prop) :
    (db.run (query script one) env).returnsResult (fun result => property (sampleRows result)) ↔
      (query script one).check (fun result _ => match result with
        | .ok rows => property rows | .error _ => False) (ExecutionContext.initial db env) := by
  rw [Run.query_returnsResult_iff one, check_query_returnsResult_iff select property
    (ExecutionContext.initial db env)]
  rfl

end Belay.Sqlite
