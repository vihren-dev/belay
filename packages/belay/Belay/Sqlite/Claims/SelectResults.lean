import Belay.Sqlite.Claims.SelectExecutionLaws

set_option doc.verso true

/-! The successful-result bridge of a SELECT (ADR 0027, D2): for a script of one SELECT, the
observation {lit}`returnsResult` of a run is the claim {lit}`Sql.check` that every branch returns a
successful result with the property. Both read the same step. A SELECT step that continues the run
gives rows, an error, a choice of at least two results or a permitted result
({name}`Belay.Sqlite.Model.runScriptStep_select_output`). The result claim covers both the
displayed sample and each branch selected from the statement meaning. -/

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

/-- If the output satisfies the result claim, each selected output gives a successful sample
list with that property.
Proof sketch: inspect the raw output, then the listed and permitted branches. -/
theorem OutputChoice.forall_queryResult_of_returnsResult {permits : Bags.Ranked (List Value) → Prop}
    {actual : Output}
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
    | permitted r => exact returns.1
    | done _ | error _ | unmodeled _ => exact returns.elim
  · cases actual with
    | oneOf results =>
      obtain ⟨rows, member, rfl⟩ := choice
      exact returns.2 rows member
    | permitted _ =>
      obtain ⟨r, admits, rfl⟩ := choice
      exact returns.2 r admits
    | done _ | rows _ | error _ | unmodeled _ => exact choice.elim

/-- For rows, an error, a nonempty choice or a permitted output, every selected observation
gives a successful sample list with the property exactly when every ranked result has that
sample-list property. Proof sketch: select each result
in turn. In the reverse direction use {name}`OutputChoice.forall_queryResult_of_returnsResult`. -/
theorem OutputChoice.forall_queryResult_iff {permits : Bags.Ranked (List Value) → Prop}
    {actual : Output}
    (shape : (∃ rows, actual = .rows rows) ∨ (∃ code, actual = .error code) ∨
      (∃ first rest, actual = .oneOf (first :: rest)) ∨ ∃ r, actual = .permitted r)
    (property : List (List Value) → Prop) :
    (∀ selected, OutputChoice permits actual selected →
      match queryResult selected with | .ok rows => property rows | .error _ => False) ↔
      actual.returnsResult permits fun result => property (sampleRows result) := by
  constructor
  · intro each
    rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨first, rest, rfl⟩ | ⟨_, rfl⟩
    · exact each _ (.actual _)
    · exact each _ (.actual _)
    · exact ⟨List.cons_ne_nil _ _, fun r member => each _ (.rows member)⟩
    · exact ⟨each _ (.actual _), fun r admits => each (.rows r) (.inr ⟨r, admits, rfl⟩)⟩
  · apply OutputChoice.forall_queryResult_of_returnsResult

/-- For every script of one SELECT and every context and property {lit}`Q` of a list of rows: the
program {name}`query` of the script checks the post "a successful list of rows with {lit}`Q`" at the
context exactly when the output of the step of the statement at the context returns a ranked result
whose rows in the order of its sample ({name}`sampleRows`) have {lit}`Q`
({name}`Output.returnsResult`). A step that ends the run gives {name}`Output.unmodeled`,
which returns nothing, and fails the check. Proof sketch: {name}`check_query` reads the step; a
SELECT has one execution ({name}`runScriptStep_select_keeps`), and its output has one of the
shapes of {name}`runScriptStep_select_output`. Thus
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
    · exact .inr (.inr (.inr ⟨r, rfl⟩))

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
          exact holds.2 r admits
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

/-! The error rules of a SELECT for the run of a script (ADR 0027, D5): a script of one SELECT
over one table whose aggregate overflows in each arrangement of its rows
({lit}`Belay.Sqlite.Model.Resolved.Query.overflowOutcome`) returns
the error {lit}`integer overflow` and no result, in every environment; a script of one calm SELECT
whose {lit}`LIMIT ?` or {lit}`OFFSET ?` value is not an integer returns the error
{lit}`datatype mismatch` and no result. The value rules of an aggregate do not hide the overflow:
they give a value only under a premise that it does not overflow. -/

/-- Calm one-table overflow rule: for every script of one statement with its values, proof that it
has one statement, database, environment, property {lit}`Q` of a result and property {lit}`E` of
a result code: when the step output on the connection of the environment equals the output of a calm query
({name}`Resolved.Statement.Calm`) with no subqueries, whose sources are the first source at a
catalog position where the database has a table, and which is no compound, has no window
parameter, an aggregate that overflows in each arrangement ({name}`Resolved.Query.overflowOutcome`
is {lean}`some true`) over the scan of the table ({name}`Resolved.sourceRows`), then

* the run of the program {name}`query` of the script returns no result with {lit}`Q`, and
* it returns an error with {lit}`E` exactly when {lit}`E` holds of the primary code of
  {name}`ExecutionError.integerOverflow`.

Proof sketch: the readiness premises of {name}`Connection.SelectReady.of_calm` without the
overflow give {name}`resolvedStepOutput_select_overflow`, an error output. -/
theorem Run.query_overflow_calmTable {script : Script} {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)]) (one : script.statements.length = 1) (db : Database)
    (env : Env) {query : Resolved.Query} {position : Nat} {table : Table}
    (observed : (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement parameters).output =
      resolvedStepOutput env.clock 0 (db.raw.connection env.counters) parameters (.query query []))
    (sources : query.sources = [.first position]) (present : db.raw.table position = some table)
    (calm : (Resolved.Statement.query query []).Calm) (single : query.compound = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (overflow : query.overflowOutcome (Resolved.EvalContext.bound parameters) (Resolved.sourceRows
      table) =
      some true)
    (property : Bags.Ranked (List Value) → Prop) (code : Nat → Prop) :
    ¬ (db.run (Belay.Sqlite.query script one) env).returnsResult property ∧
      ((db.run (Belay.Sqlite.query script one) env).returnsError code ↔
        code ExecutionError.integerOverflow.primaryCode) := by
  have context : (db.raw.connection env.counters).queryContextAt 0 parameters query [] =
      Resolved.EvalContext.bound parameters := Connection.queryContext_of_quiet _ parameters query calm.quiet
  have faultless := calm.faultless_nil (db.raw.connection env.counters) parameters (rows := Resolved.sourceRows table)
  rw [Run.query_returnsResult_iff one, Run.query_returnsError_iff one]
  have same : script.statements[0]'(by rw [one]; exact Nat.one_pos) = (statement, parameters) := by simp [head]
  rw [same, observed]
  rw [resolvedStepOutput_select_overflow env.clock 0 _ parameters (value := 0) (by simp [statementClock, calm.readsClock]) single
    (calm.firstUnknown _) (by rw [context]; exact Resolved.Query.source_first _ query _ position table sources present)
    calm.subqueries_plain (by simp) (Resolved.Query.bindWindow_literal parameters query limitParameter offsetParameter)
    (by rw [context]; exact overflow) (Resolved.Query.mustFail_of_faultless _ query _ faultless)
    (Resolved.Query.mayFail_of_faultless _ query _ calm.query_plain faultless)
    (by simp [Resolved.Query.coveredWith, sources, single, Resolved.QuerySource.first,
      Resolved.Source.isSubquery])]
  simp [Output.returnsResult, Output.returnsError]

/-- Calm mismatch rule: for every script of one statement with its values, proof that it has one
statement, database, environment, source rows {lit}`source`, property {lit}`Q` of a result and
property {lit}`E` of a result code: when the statement output on the runtime connection equals
the output of a calm query ({name}`Resolved.Statement.Calm`) with subqueries that is no compound,
the query's sources give {lit}`source` over the database in the statement context
({name}`Resolved.EvalContext.statement`), {lit}`source` has no possible fault, and the window does
not bind to the values ({name}`Resolved.Query.bindWindow` gives none), and dispatch selects the
block evaluator or reports a nested mismatch, then

* the run of the program {name}`query` of the script returns no result with {lit}`Q`, and
* it returns an error with {lit}`E` exactly when {lit}`E` holds of the primary code of
  {name}`ExecutionError.datatypeMismatch`.

Proof sketch: {name}`resolvedStepOutput_select_mismatch` in the statement context
({name}`Connection.queryContext_calm`) gives an error output. -/
theorem Run.query_mismatch {script : Script} {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)]) (one : script.statements.length = 1) (db : Database)
    (env : Env) {query : Resolved.Query} {subqueries : List Resolved.Query}
    {source : Resolved.SourceRows}
    (observed : (runScriptStep runContext env.clock 0 (db.raw.connection env.counters) statement parameters).output =
      resolvedStepOutput env.clock 0 (db.raw.connection env.counters) parameters (.query query subqueries))
    (calm : (Resolved.Statement.query query subqueries).Calm) (single : query.compound = none)
    (found : query.source (Resolved.EvalContext.statement parameters db.raw subqueries) db.raw = some source)
    (sourceCertain : source.fault ≠ .may) (mismatch : query.bindWindow parameters = none)
    (property : Bags.Ranked (List Value) → Prop) (code : Nat → Prop)
    (dispatch : let conn := db.raw.connection env.counters
      let answer := query.nestedAnswer subqueries (conn.queryContext parameters query subqueries)
        db.raw none (query.runOn 0
          (conn.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
          parameters db.raw subqueries)
      answer = none ∨ answer = some .mismatch := by exact Or.inl rfl) :
    ¬ (db.run (Belay.Sqlite.query script one) env).returnsResult property ∧
      ((db.run (Belay.Sqlite.query script one) env).returnsError code ↔
        code ExecutionError.datatypeMismatch.primaryCode) := by
  have context : (db.raw.connection env.counters).queryContextAt 0 parameters query subqueries =
      Resolved.EvalContext.statement parameters db.raw subqueries :=
    Connection.queryContext_calm _ parameters query subqueries calm
  rw [Run.query_returnsResult_iff one, Run.query_returnsError_iff one]
  have same : script.statements[0]'(by rw [one]; exact Nat.one_pos) = (statement, parameters) := by simp [head]
  rw [same, observed]
  rw [resolvedStepOutput_select_mismatch env.clock 0 _ parameters (value := 0)
    (by simp [statementClock, calm.readsClock]) single (calm.firstUnknown _) (by rw [context]; exact found)
    calm.subqueries_plain sourceCertain mismatch dispatch]
  simp [Output.returnsResult, Output.returnsError]

/-! The error bridge of a SELECT: for a script of one SELECT, the observation {lit}`returnsError` of a
run is the claim {lit}`Sql.check` that every branch returns an error with the property. It is the
error counterpart of the successful-result bridge and serves {lit}`Fails`. -/

/-- For every output that is rows, an error, a choice of at least two results or a permitted
result, and every property {lit}`E` of a result code: each output that may be selected from it has
a {name}`queryResult` that is an error with a code that satisfies {lit}`E`, exactly when the output
is such an error ({name}`Output.returnsError`). A result, also an empty one, is no error, and a
permitted result is a successful result. Proof sketch: by the four shapes. -/
theorem OutputChoice.forall_queryError_iff {permits : Bags.Ranked (List Value) → Prop}
    {actual : Output}
    (shape : (∃ rows, actual = .rows rows) ∨ (∃ code, actual = .error code) ∨
      (∃ first second rest, actual = .oneOf (first :: second :: rest)) ∨
      ∃ sample, actual = .permitted sample)
    (property : Nat → Prop) :
    (∀ selected, OutputChoice permits actual selected →
      match queryResult selected with | .ok _ => False | .error code => property code) ↔
    actual.returnsError property := by
  rcases shape with ⟨rows, rfl⟩ | ⟨code, rfl⟩ | ⟨first, second, rest, rfl⟩ | ⟨sample, rfl⟩
  · simp only [Output.returnsError, iff_false]
    exact fun each => each _ (OutputChoice.actual _)
  · constructor
    · exact fun each => each _ (OutputChoice.actual _)
    · rintro holds selected (rfl | absurd)
      · exact holds
      · exact absurd.elim
  all_goals
    simp only [Output.returnsError, iff_false]
    exact fun each => each _ (OutputChoice.actual _)

/-- For every script of one SELECT, context and property {lit}`E` of a result code: the program
{name}`query` of the script checks the post "an error with a code that satisfies {lit}`E`" at the
context exactly when the output of the step is such an error ({name}`Output.returnsError`). A step
that ends the run fails the check. Proof sketch: as {name}`check_query_returnsResult_iff`, with
{name}`OutputChoice.forall_queryError_iff`. -/
theorem check_query_returnsError_iff {script : Script} {one : script.statements.length = 1}
    (select : script.isSelect = true) (property : Nat → Prop) (state : ExecutionContext) :
    (query script one).check (fun result _ => match result with | .ok _ => False | .error code => property code) state ↔
      (runScriptStep runContext state.clock state.index state.connection (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
        (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2).output.returnsError property := by
  obtain ⟨values, columns, source, joins, filter, groupBy, orderBy, limit, offset, subqueries, having, distinct, compound,
    same⟩ := Script.select_shape select
  obtain rfl : script = ⟨[(.select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound,
      values)]⟩ := by cases script; simp_all
  rw [check_query]
  simp only [List.getElem_cons_zero]
  cases step : runScriptStep runContext state.clock state.index state.connection
      (.select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound) values with
  | ended reason => simp [RunStep.output, Output.returnsError]
  | continued actual next others =>
    obtain ⟨rfl, rfl⟩ := runScriptStep_select_keeps step
    simp only [RunStep.output, RunStep.executions, List.mem_singleton, forall_eq]
    exact OutputChoice.forall_queryError_iff (runScriptStep_select_output step) property

/-- For every script of one SELECT, database, environment and property {lit}`E` of a result code: the
run of {name}`query` of the script returns an error with {lit}`E` exactly when the program checks the
post "an error with a code that satisfies {lit}`E`" from the new connection of the environment. A
successful result, also an empty one, satisfies neither side. Proof sketch:
{name}`Run.query_returnsError_iff` and {name}`check_query_returnsError_iff`. -/
theorem Run.returnsError_query_iff {script : Script} {one : script.statements.length = 1}
    (select : script.isSelect = true) (db : Database) (env : Env) (property : Nat → Prop) :
    (db.run (query script one) env).returnsError property ↔
      (query script one).check (fun result _ => match result with
        | .ok _ => False | .error code => property code) (ExecutionContext.initial db env) := by
  rw [Run.query_returnsError_iff one, check_query_returnsError_iff select]
  rfl

end Belay.Sqlite
