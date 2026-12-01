import Belay.Sqlite.Programs.Claims.ReadStepRule
import Belay.Sqlite.Programs.Scripts.Success

set_option doc.verso true

/-! The check of a program at a step whose output is a permitted result ({lit}`Output.permitted`,
ADR 0035 D9 (p2)): the program continues with the raw output and with the rows of each result
that the step permits ({lit}`runScriptPermits`). For a query, these results are the results that
the meaning of the query permits, so that a proof continues with goals over the meaning
({lit}`Resolved.Query.meaning`), which the rules of {lit}`sql_select` read. -/

namespace Belay.Sqlite
open Model

/-- For every program step with an output {lit}`Output.permitted sample` and no other execution,
continuation and post: the program checks the post at the context exactly when

* the continuation checks the post on the raw output, at the context after the step with it, and
* for each result that the step permits ({name}`runScriptPermits`), the continuation checks the
  post on {lit}`Output.rows result`, at the context after the step with that output.

Proof sketch: the case {lit}`.permitted` of {name}`Sql.check_exec` with one execution. -/
theorem Sql.check_exec_permitted {α : Type} {statement : Syntax.Statement} {values : List Value}
    {rest : Output → Sql α} {post : α → ExecutionContext → Prop} {state : ExecutionContext}
    {sample : Bags.Ranked (List Value)} {next : Connection}
    (step : runScriptStep runContext state.clock state.index state.connection statement values =
      .continued (.permitted sample) next []) :
    (Sql.exec statement values rest).check post state ↔
      (rest (.permitted sample)).check post (state.next (.permitted sample) next) ∧
        ∀ result, runScriptPermits runContext state.clock state.index state.connection statement
          values result → (rest (.rows result)).check post (state.next (.rows result) next) := by
  rw [Sql.check_exec]
  simp only [step, RunStep.executions, List.mem_singleton, forall_eq]

/-- For every program step with an output {lit}`Output.permitted sample` and no other execution,
and continuation: the program succeeds from the clock, index and connection
({name}`Sql.SucceedsFrom`) exactly when

* the continuation succeeds on the raw output from the next index and connection, and
* for each result that the step permits ({name}`runScriptPermits`), the continuation succeeds on
  {lit}`Output.rows result` from the next index and connection.

Proof sketch: {name}`Sql.succeedsFrom_continued`; a permitted output is no error. -/
theorem Sql.succeedsFrom_permitted {α : Type} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {values : List Value}
    {rest : Output → Sql α} {sample : Bags.Ranked (List Value)} {next : Connection}
    (step : runScriptStep runContext clock index connection statement values =
      .continued (.permitted sample) next []) :
    (Sql.exec statement values rest).SucceedsFrom clock index connection ↔
      (rest (.permitted sample)).SucceedsFrom clock (index + 1) next ∧
        ∀ result, runScriptPermits runContext clock index connection statement values result →
          (rest (.rows result)).SucceedsFrom clock (index + 1) next := by
  rw [Sql.succeedsFrom_continued step rfl]
  simp [Sql.ExecutionSucceeds, Output.isError]

/-- For every script of one statement, post and context at which the step of the statement has
an output {lit}`Output.permitted sample` and no other execution: the program {name}`query` of the
script checks the post exactly when

* the post holds for the rows of the sample ({name}`sampleRows`), at the context after the step
  with the raw output, and
* for each result that the step permits ({name}`runScriptPermits`), the post holds for its rows,
  at the context after the step with {lit}`Output.rows result`.

Proof sketch: {name}`check_query` at the step, then the case {lit}`.permitted` of
{name}`OutputChoice.forall_iff`. -/
theorem check_query_permitted_iff {script : Script} {one : script.statements.length = 1}
    {post : Except Nat (List (List Value)) → ExecutionContext → Prop} {state : ExecutionContext}
    {sample : Bags.Ranked (List Value)} {next : Connection}
    (step : runScriptStep runContext state.clock state.index state.connection
      (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
      (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2 =
        .continued (.permitted sample) next []) :
    (query script one).check post state ↔
      post (.ok (sampleRows sample)) (state.next (.permitted sample) next) ∧
        ∀ result, runScriptPermits runContext state.clock state.index state.connection
            (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
            (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2 result →
          post (.ok (sampleRows result)) (state.next (.rows result) next) := by
  rw [check_query]
  revert step
  generalize script.statements[0]'(by rw [one]; exact Nat.one_pos) = entry
  rcases entry with ⟨statement, values⟩
  intro step
  simp only [step, RunStep.executions, List.mem_singleton, forall_eq]
  rw [OutputChoice.forall_iff]
  simp [OutputChoice.Checked, queryResult]

/-- The context of the meaning of a resolved query statement at a clock value with the values
bound to its parameters, on a connection: {name}`Resolved.statementContext` with the counters of
the connection that the statement reads, its database and the subqueries. -/
abbrev permittedContext (connection : Connection) (value : Int) (values : List Value)
    (selected : Resolved.Query) (nested : List Resolved.Query) : Resolved.EvalContext :=
  Resolved.statementContext value
    (connection.state.counters.view (Resolved.Statement.query selected nested).counterReads) values
    connection.state.database nested

/-- For every context, script of one SELECT statement with its values and post: if

* the output of the step of the statement is a permitted result ({name}`Output.isPermitted`),
* the statement resolves to a query with its subqueries, and the clock of the statement at the
  index of the context is a clock value ({name}`statementClock`),
* no source of the query is a subquery, and the sources of the query give source rows in the
  context of the statement ({name}`permittedContext`) on the database of the connection, and
* for each ranked result that the meaning of the query block on the bag of these rows permits
  ({name}`Resolved.Query.meaningOn`), each list of rows that it permits
  ({name}`Bags.Ranked.arrange`) and each output, the post holds for the list at the context after
  the step with that output and the connection of the start,

then the program {name}`query` of the script checks the post at the context. The rule reads only
the meaning, so a proof of the last premise uses the meaning rules of {lit}`sql_select`. Proof
sketch: the step permits the canonical form of each result of the meaning
({name}`runScriptPermits_query_iff`, {name}`Resolved.Query.meaning_iff`), its raw sample among
them ({name}`runScriptPermits_of_output`); the rows of a canonical form are a list that the result
permits ({name}`Bags.Ranked.arrange_canon`); {name}`Sql.check_query_select` gives the rest. -/
theorem Sql.check_query_permitted {ctx : ExecutionContext} {script : Script}
    {one : script.statements.length = 1} {statement : Syntax.Statement} {values : List Value}
    {columns source joins filter groupBy orderBy limit offset subqueries having distinct compound}
    {selected : Resolved.Query} {nested : List Resolved.Query} {after : ResolveState} {value : Int}
    {rows : Resolved.SourceRows} {post : Except Nat (List (List Value)) → ExecutionContext → Prop}
    (isStatement : script.statements = [(statement, values)])
    (isSelect : statement = .select columns source joins filter groupBy orderBy limit offset
      subqueries having distinct compound)
    (permitted : (runScriptStep runContext ctx.clock ctx.index ctx.connection statement
      values).output.isPermitted = true)
    (resolved : resolveStatement runContext ctx.connection.resolveState statement =
      .ok (.query selected nested, after))
    (clocked : statementClock ctx.clock ctx.index (.query selected nested) = some value)
    (plain : selected.sources.all (!·.source.isSubquery) = true)
    (found : selected.source (permittedContext ctx.connection value values selected nested)
      ctx.connection.state.database = some rows)
    (reached : ∀ meant, selected.meaningOn (permittedContext ctx.connection value values selected
        nested) (Bags.Bag.ofList rows.rows) meant → ∀ list, meant.arrange list →
      ∀ chosen, post (.ok list) (ctx.next chosen ctx.connection)) :
    (query script one).check post ctx := by
  have each : ∀ result, runScriptPermits runContext ctx.clock ctx.index ctx.connection statement
      values result → ∀ chosen,
        post (.ok (sampleRows result)) (ctx.next chosen ctx.connection) := by
    intro result holds chosen
    obtain ⟨meant, meaning, rfl⟩ := (runScriptPermits_query_iff permitted resolved clocked
      result).mp holds
    rw [Resolved.Query.meaning_iff plain found] at meaning
    refine reached meant meaning _ ?_ chosen
    rw [← Bags.Ranked.arrange_canon]
    exact Bags.Ranked.arrange_flatMap_sample _ _
  obtain ⟨sample, next, others, step⟩ : ∃ sample next others,
      runScriptStep runContext ctx.clock ctx.index ctx.connection statement values =
        .continued (.permitted sample) next others := by
    revert permitted
    cases runScriptStep runContext ctx.clock ctx.index ctx.connection statement values with
    | ended _ => simp [RunStep.output, Output.isPermitted]
    | continued out next others =>
      cases out <;> simp [RunStep.output, Output.isPermitted]
  have raw := runScriptPermits_of_output (congrArg RunStep.output step)
  refine Sql.check_query_select isStatement isSelect ⟨_, _, _, step⟩ fun chosen choice => ?_
  rw [step] at choice
  rcases choice with rfl | ⟨result, holds, rfl⟩
  · exact each sample raw _
  · exact each result holds _

end Belay.Sqlite
