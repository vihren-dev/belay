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

/-- For each output that shows a result ({name}`Output.Shows`), the query result of the output
({name}`queryResult`) is the list of the rows of the result in the order of its sample
({name}`sampleRows`). Proof sketch: by the three cases of the formula. -/
theorem queryResult_of_shows {output : Output} {result : Bags.Ranked (List Value)}
    (shows : output.Shows result) : queryResult output = .ok (sampleRows result) := by
  rcases shows with rfl | rfl | ⟨rest, rfl⟩ <;> rfl

/-- The bridge rule of a ready read (ADR 0035, D9): for every context, script of one SELECT
statement with its values and post, if

* the statement resolves to a query with its subqueries, the clock of the statement at the index
  of the context is a clock value ({name}`statementClock`), and the statement reads no unknown
  counter,
* the root expressions contain no subquery, the meaning covers the statement
  ({name}`Resolved.Query.coveredWith`), and the readiness check
  of the query in the context of the statement ({name}`Connection.queryContextAt`) gives
  {name}`Resolved.Readiness.noneFails`,
* the sources of the query give source rows in that context on the database of the connection,
  and
* for each ranked result that the meaning of the query block on the bag of these rows permits
  ({name}`Resolved.Query.meaningOn`), each list of rows that it permits
  ({name}`Bags.Ranked.arrange`) and each output that shows its canonical form
  ({name}`Output.Shows`, {name}`Bags.Ranked.canon`), the post holds for the list at the context
  after the step with that output and the connection of the start,

then the program {name}`query` of the script checks the post at the context. A post can inspect
the chosen output in the
trace through {name}`Output.Shows`. The rule covers both listed and permitted outputs, also
on a database that is a variable. Proof sketch: {name}`runScriptStep_query_meaning`
gives the step and its results; each output that a program can select shows one of them
({name}`OutputChoice`, {name}`runScriptPermits_of_output`); the rows of a canonical form are a list
that the result permits ({name}`Bags.Ranked.arrange_canon`); {name}`Sql.check_query_select` gives
the rest. -/
theorem Sql.check_query_meaning {ctx : ExecutionContext} {script : Script}
    {one : script.statements.length = 1} {statement : Syntax.Statement} {values : List Value}
    {columns source joins filter groupBy orderBy limit offset subqueries having distinct compound}
    {selected : Resolved.Query} {nested : List Resolved.Query} {after : ResolveState} {value : Int}
    {rows : Resolved.SourceRows} {post : Except Nat (List (List Value)) → ExecutionContext → Prop}
    (isStatement : script.statements = [(statement, values)])
    (isSelect : statement = .select columns source joins filter groupBy orderBy limit offset
      subqueries having distinct compound)
    (resolved : resolveStatement runContext ctx.connection.resolveState statement =
      .ok (.query selected nested, after))
    (clocked : statementClock ctx.clock ctx.index (.query selected nested) = some value)
    (known : ctx.connection.state.counters.firstUnknown
      (Resolved.Statement.query selected nested).counterReads = none)
    (clean : selected.withoutExpressionSubqueries = true)
    (covered : selected.coveredWith nested = true)
    (ready : selected.readiness (ctx.connection.queryContextAt value values selected nested)
      ctx.connection.state.database = .noneFails)
    (found : selected.source (ctx.connection.queryContextAt value values selected nested)
      ctx.connection.state.database = some rows)
    (reached : ∀ meant, selected.meaningOn (ctx.connection.queryContextAt value values selected
        nested) (Bags.Bag.ofList rows.rows) meant → ∀ list, meant.arrange list →
      ∀ chosen : Output, chosen.Shows meant.canon →
        post (.ok list) (ctx.next chosen ctx.connection)) :
    (query script one).check post ctx := by
  obtain ⟨output, next, others, step, ⟨first, shows⟩, admits⟩ :=
    runScriptStep_query_meaning (parameters := values) resolved clocked known (fun _ => clean) covered ready
  have plain : selected.sources.all (!·.source.isSubquery) = true := by
    simp only [Resolved.Query.coveredWith, Bool.and_eq_true] at covered
    exact covered.2
  have each : ∀ result, ((output = .rows result ∨
        ∃ choices, output = .oneOf choices ∧ result ∈ choices) ∨
      runScriptPermits runContext ctx.clock ctx.index ctx.connection statement values result) →
      ∀ chosen : Output, chosen.Shows result →
        post (queryResult chosen) (ctx.next chosen ctx.connection) := by
    intro result holds chosen chosenShows
    obtain ⟨meant, meaning, rfl⟩ := (admits result).mp holds
    obtain ⟨⟨empty, simple⟩, _⟩ := Bool.and_eq_true_iff.mp covered |>.imp_left Bool.and_eq_true_iff.mp
    have noBodies := List.isEmpty_iff.mp empty
    subst nested
    have cleanAll : [selected].all Resolved.Query.withoutExpressionSubqueries = true := by
      simp [clean]
    rw [Resolved.Query.meaning_iff (Option.isNone_iff_eq_none.mp simple) plain cleanAll found _
      rfl] at meaning
    rw [queryResult_of_shows chosenShows]
    refine reached meant meaning _ ?_ chosen chosenShows
    rw [← Bags.Ranked.arrange_canon]
    exact Bags.Ranked.arrange_flatMap_sample _ _
  refine Sql.check_query_select isStatement isSelect ⟨_, _, _, step⟩ fun chosen choice => ?_
  rw [step] at choice
  simp only [RunStep.output] at choice
  rcases choice with rfl | choice
  · refine each first ?_ _ shows
    rcases shows with rfl | rfl | ⟨rest, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (runScriptPermits_of_output (by
        intro q subs after h _
        rw [resolved] at h
        cases h
        exact clean) (by rw [step]; rfl))
    · exact Or.inl (Or.inr ⟨_, rfl, List.mem_cons_self⟩)
  · cases output with
    | oneOf choices =>
      obtain ⟨result, member, rfl⟩ := choice
      exact each result (Or.inl (Or.inr ⟨choices, rfl, member⟩)) _ (Or.inl rfl)
    | permitted _ =>
      obtain ⟨result, holds, rfl⟩ := choice
      exact each result (Or.inr holds) _ (Or.inl rfl)
    | rows _ | done _ | error _ | unmodeled _ => exact choice.elim

end Belay.Sqlite
