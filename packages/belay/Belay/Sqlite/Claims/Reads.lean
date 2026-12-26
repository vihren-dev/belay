import Belay.Sqlite.Claims.Send
import Belay.Sqlite.Claims.Frames

set_option doc.verso true

/-! Apply a single-table read certificate to every successful branch of a migration. -/

namespace Belay.Sqlite
open Model

/-- If the catalog of a schema finds a table at a position, every database with that
catalog finds a table of the same definition there under the same name. Its rows are
the rows of that database. Proof sketch: the shared catalog gives the lookup and the
database supplies the rows at that position. -/
theorem Database.tableNamed_of_hasCatalog {db schema : Database} (same : db.HasCatalog schema)
    {name : Identifier} {position : Nat} {shape : CatalogTable}
    (lookup : schema.raw.catalog.findTable name = some (position, shape)) :
    ∃ table, db.raw.tableNamed name = some (position, table) ∧ table.shape = shape := by
  rw [← same] at lookup
  exact ⟨_, by rw [Model.Database.tableNamed_of_findTable lookup,
    Model.Database.table_of_findTable _ _ _ _ lookup]; rfl, rfl⟩

/-- Every row scanned from a table in a valid database has one cell for each column
of its definition. Proof sketch: the scan permutes stored rows, and validity gives
the width of every stored row. -/
theorem Database.sourceRow_width (db : Database) {position : Nat} {table : Table}
    (present : db.raw.table position = some table) {row : List Value} (scanned : row ∈ Resolved.sourceRows table) :
    row.length = table.shape.columns.length := by
  obtain ⟨stored, member, rfl⟩ := List.mem_map.mp scanned
  exact db.valid.admitted.rowsWide position table present stored (table.scanRows_perm.mem_iff.mp member)

namespace KeptRead

/-- For every migration that resolves on a schema, suppose a named table has a certified
read using its column count, the table check carries it to a final position found by the
same name, and both actual steps realize the respective certified scans. Then the migration
preserves that read with any given parameter values on every database with the schema.
The success domain of {name}`Migration.QueryPreserves` imposes no obligation when the
migration fails. Proof sketch: the schema and table path laws apply to every successful
branch. Equal table rows and the width of valid rows discharge the read certificate. -/
theorem «preserves» {schema : Database} {migration : Script} {statement : Syntax.Statement} (values : List Value)
    {name : Identifier} {position destination : Nat} {shape finalShape : CatalogTable}
    {path : List Resolved.Statement} {final : ResolveState}
    {certificate : ReadCertificate}
    (readOnly : (⟨[(statement, values)]⟩ : Script).isQuery = true)
    (checked : resolveFrom runContext 0 schema.raw.connection.resolveState (migration.statements.map Prod.fst) =
      .ok (path, final))
    (lookup : schema.raw.catalog.findTable name = some (position, shape))
    (validRead : certificate.Valid) (width : certificate.width = shape.columns.length)
    (originalScan : ∀ connection : Connection, connection.resolveState = schema.raw.connection.resolveState →
      certificate.Scans runContext statement connection)
    (place : certificate.position = position)
    (frame : schema.raw.connection.resolveState.tablePosition path migration.statements.length position =
      some destination)
    (lookupAfter : final.catalog.findTable name = some (destination, finalShape))
    (movedScan : ∀ connection : Connection, connection.resolveState = final →
      (certificate.moved destination).Scans runContext statement connection) :
    Migration.QueryPreserves (send migration) ⟨[(statement, values)]⟩ (·.HasCatalog schema) readOnly := by
  intro db pre env complete
  obtain ⟨table, named, shapeEq⟩ := Database.tableNamed_of_hasCatalog pre lookup
  have present := (Model.Database.tableNamed_some named).2
  have start : (db.raw.connection env.counters).resolveState = schema.raw.connection.resolveState := by
    simp [Database.Raw.connection, Connection.resolveState, Database.HasCatalog] at pre ⊢
    exact pre
  exact ReadCertificate.preservesAt (send migration) validRead statement values (fun _ => True)
    (ExecutionContext.initial db env) fun domain branch ran => by
      have ok := (Sql.succeedsFrom_iff_branches _ _ _ _).mp domain.2 branch ran
      have valid : (db.raw.connection env.counters).state.Holds (Database.Valid Profile.pinned) :=
        ⟨db.valid, fun _ shown => by simp [Database.Raw.connection] at shown⟩
      have ended := sendStatements_branch_resolveState checked start valid ran ok.1 ok.2
      have tableAt := sendStatements_branch_keepsTable checked frame start valid present ran ok.1 ok.2
      have catalog : branch.connection.state.database.catalog = final.catalog := congrArg ResolveState.catalog ended
      rw [← catalog] at lookupAfter
      refine ⟨originalScan _ start,
        name, destination, table, table, fun _ => [], ?_, ?_, movedScan _ ended, by simp, ?_⟩
      · rw [place]; exact named
      · rw [Model.Database.tableNamed_of_findTable lookupAfter, tableAt]; rfl
      · intro row member
        simp only [width, ← shapeEq, db.sourceRow_width present member, Nat.le_refl]

end KeptRead
end Belay.Sqlite

/-! The rules for one sent or read SELECT at any context (ADR 0017, S6): the post must hold for every
output that SQLite may select from the output of the step, and the connection stays. -/

namespace Belay.Sqlite
open Belay.Sqlite Model

/-- For every context, script of one SELECT statement and post: a program that reads the single value of the
script checks the post when the step of the statement continues, and the post holds for every output that
SQLite may select from the output of the step. The reached context is the context after the step with the
selected output, and its connection is the connection of the start: a SELECT changes nothing, also when it
fails. The value is {name}`singleValue` of the selected result, so it is {lean}`(none : Option Value)` when the
query fails or does not give exactly one value. Proof sketch: {name}`check_single_of_statement` for the
step; {name}`runScriptStep_select_keeps` gives the connection and that there is no other execution, and the
execution of the step is its own. -/
theorem Sql.check_single_select {ctx : ExecutionContext} {script : Script}
    {one : script.statements.length = 1} {statement : Syntax.Statement} {values : List Value}
    {columns source joins filter groupBy orderBy limit offset subqueries having distinct compound}
    {post : Option Value → ExecutionContext → Prop}
    (isStatement : script.statements = [(statement, values)])
    (isSelect : statement =
      .select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound)
    (modeled : ∃ output next others,
      runScriptStep runContext ctx.clock ctx.index ctx.connection statement values = .continued output next others)
    (reached : ∀ selected : Reply,
      Reply.Allowed (runScriptPermits runContext ctx.clock ctx.index ctx.connection statement values)
        (runScriptStep runContext ctx.clock ctx.index ctx.connection statement values).output
            selected →
        post (singleValue (queryResult selected)) (ctx.next (runScriptStep runContext ctx.clock ctx.index ctx.connection
          statement values).output selected ctx.connection)) :
    (single script one).check post ctx := by
  refine (check_single_of_statement script one isStatement post ctx).2 ?_
  obtain ⟨output, next, others, step⟩ := modeled
  rw [step]
  obtain ⟨rfl, rfl⟩ := runScriptStep_select_keeps (isSelect ▸ step)
  intro found member selected choice
  obtain rfl := Sql.Branch.found_eq step member
  simpa only [step, RunStep.output] using reached selected (by rw [step]; exact choice)

/-- For every context, script of one SELECT statement and post: a program that reads the rows of the script
checks the post when the step continues, and the post holds for every output that SQLite may select from the
output of the step, with the context after the step and the connection of the start. The value is
{name}`queryResult` of the selected output. Proof sketch: {name}`check_query` for the step, and
{name}`runScriptStep_select_keeps` as for {name}`Sql.check_single_select`. -/
theorem Sql.check_query_select {ctx : ExecutionContext} {script : Script}
    {one : script.statements.length = 1} {statement : Syntax.Statement} {values : List Value}
    {columns source joins filter groupBy orderBy limit offset subqueries having distinct compound}
    {post : Except Nat (List (List Value)) → ExecutionContext → Prop}
    (isStatement : script.statements = [(statement, values)])
    (isSelect : statement =
      .select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound)
    (modeled : ∃ output next others,
      runScriptStep runContext ctx.clock ctx.index ctx.connection statement values = .continued output next others)
    (reached : ∀ selected : Reply,
      Reply.Allowed (runScriptPermits runContext ctx.clock ctx.index ctx.connection statement values)
        (runScriptStep runContext ctx.clock ctx.index ctx.connection statement values).output
            selected →
        post (queryResult selected) (ctx.next (runScriptStep runContext ctx.clock ctx.index ctx.connection
          statement values).output selected ctx.connection)) :
    (query script one).check post ctx := by
  rw [check_query]
  obtain ⟨output, next, others, step⟩ := modeled
  obtain rfl : script = ⟨[(statement, values)]⟩ := by cases script; simp_all
  simp only [List.getElem_cons_zero]
  rw [step]
  obtain ⟨rfl, rfl⟩ := runScriptStep_select_keeps (isSelect ▸ step)
  intro found member selected choice
  obtain rfl := Sql.Branch.found_eq step member
  simpa only [step, RunStep.output] using reached selected (by rw [step]; exact choice)

/-- For every context, SELECT statement with its values, and post: a program that sends the statement checks the
post when the step of the statement continues, and the post holds for every output that SQLite may select from
the output of the step. The output list is the selected output alone, the reached context is the context after
the step with that output, and its connection is the connection of the start. In plain words, this rule covers a
sent read whose result is a choice between results. Proof sketch: {name}`Sql.check_continued` for the step;
{name}`runScriptStep_select_keeps` gives the connection and that there is no other execution; the rest of the
program is pure. -/
theorem Sql.check_send_select {ctx : ExecutionContext} {statement : Syntax.Statement} {values : List Value}
    {columns source joins filter groupBy orderBy limit offset subqueries having distinct compound}
    {post : List Reply → ExecutionContext → Prop}
    (isSelect : statement =
      .select columns source joins filter groupBy orderBy limit offset subqueries having distinct compound)
    (modeled : ∃ output next others,
      runScriptStep runContext ctx.clock ctx.index ctx.connection statement values = .continued output next others)
    (reached : ∀ selected : Reply,
      Reply.Allowed (runScriptPermits runContext ctx.clock ctx.index ctx.connection statement values)
        (runScriptStep runContext ctx.clock ctx.index ctx.connection statement values).output
            selected →
        post [selected] (ctx.next (runScriptStep runContext ctx.clock ctx.index ctx.connection
          statement values).output selected ctx.connection)) :
    (send ⟨[(statement, values)]⟩).check post ctx := by
  obtain ⟨output, next, others, step⟩ := modeled
  obtain ⟨rfl, rfl⟩ := runScriptStep_select_keeps (isSelect ▸ step)
  unfold send
  simp only [sendStatements]
  rw [Sql.check_continued step]
  intro found member selected choice
  obtain rfl := Sql.Branch.found_eq step member
  simp only [Sql.check_map, Sql.check_pure]
  simpa only [step, RunStep.output] using reached selected (by rw [step]; exact choice)

/-! The check of a program at a step whose output is a permitted result ({lit}`Output.permitted`,
ADR 0035 D9 (p2)): the program continues with every arrangement of each result
that the step permits ({lit}`runScriptPermits`). For a query, these results are the results that
the meaning of the query permits, so that a proof continues with goals over the meaning
({lit}`Resolved.Query.meaning`), which the rules of {lit}`sql_select` read. -/

open Model

/-- A predicate result requires the continuation on every arrangement of the
sample and of each additional permitted ranking. Proof sketch: specialize
the one-execution case of {name}`Sql.check_exec`. -/
theorem Sql.check_exec_permitted {α : Type} {statement : Syntax.Statement} {values : List Value}
    {rest : Reply → Sql α} {post : α → ExecutionContext → Prop} {state : ExecutionContext}
    {sample : Bags.Ranked (List Value)} {next : Connection}
    (step : runScriptStep runContext state.clock state.index state.connection statement values =
      .continued (.permitted sample) next []) :
    (Sql.exec statement values rest).check post state ↔
      (∀ xs, sample.arrange xs → (rest (.rows xs)).check post (state.next (.permitted sample) (.rows xs) next)) ∧
        ∀ result, runScriptPermits runContext state.clock state.index state.connection statement
          values result → ∀ xs, result.arrange xs →
            (rest (.rows xs)).check post (state.next (.permitted sample) (.rows xs) next) := by
  rw [Sql.check_exec]
  simp only [step, RunStep.executions, List.mem_singleton, forall_eq]
  rfl

/-- Success requires every permitted concrete continuation to succeed.
Proof sketch: unfold success for the single predicate descriptor. -/
theorem Sql.succeedsFrom_permitted {α : Type} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {values : List Value}
    {rest : Reply → Sql α} {sample : Bags.Ranked (List Value)} {next : Connection}
    (step : runScriptStep runContext clock index connection statement values =
      .continued (.permitted sample) next []) :
    (Sql.exec statement values rest).SucceedsFrom clock index connection ↔
      (∀ xs, sample.arrange xs → (rest (.rows xs)).SucceedsFrom clock (index + 1) next) ∧
        ∀ result, runScriptPermits runContext clock index connection statement values result →
          ∀ xs, result.arrange xs → (rest (.rows xs)).SucceedsFrom clock (index + 1) next := by
  rw [Sql.succeedsFrom_continued step rfl]
  simp [Sql.ExecutionSucceeds, Output.isError]
  rfl

/-- A predicate query checks its postcondition on all arrangements, retaining
the original evidence in the context. Proof sketch: use {name}`Reply.checked_iff`
with the available sample. -/
theorem check_query_permitted_iff {script : Script} {one : script.statements.length = 1}
    {post : Except Nat (List (List Value)) → ExecutionContext → Prop} {state : ExecutionContext}
    {sample : Bags.Ranked (List Value)} {next : Connection}
    (step : runScriptStep runContext state.clock state.index state.connection
      (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
      (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2 =
        .continued (.permitted sample) next []) :
    (query script one).check post state ↔
      (∀ xs, sample.arrange xs → post (.ok xs) (state.next (.permitted sample) (.rows xs) next)) ∧
        ∀ result, runScriptPermits runContext state.clock state.index state.connection
            (script.statements[0]'(by rw [one]; exact Nat.one_pos)).1
            (script.statements[0]'(by rw [one]; exact Nat.one_pos)).2 result →
          ∀ xs, result.arrange xs → post (.ok xs) (state.next (.permitted sample) (.rows xs) next) := by
  rw [check_query]
  revert step
  generalize script.statements[0]'(by rw [one]; exact Nat.one_pos) = entry
  rcases entry with ⟨statement, values⟩
  intro step
  simp only [step, RunStep.executions, List.mem_singleton, forall_eq]
  rw [← Reply.checked_iff _ _ _ ⟨_, rfl⟩]
  rfl

/-- A ready SELECT checks a postcondition if it holds for every arrangement
of every result in the query meaning. The reached context keeps both the
step descriptor and the concrete list. Proof sketch: identify the permitted
ranking by {name}`runScriptStep_query_meaning`, then transfer its arrangement
through canonicalization. -/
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
      post (.ok list) (ctx.next (runScriptStep runContext ctx.clock ctx.index ctx.connection
        statement values).output (.rows list) ctx.connection)) :
    (query script one).check post ctx := by
  obtain ⟨output, next, others, step, ⟨first, shows⟩, admits⟩ :=
    runScriptStep_query_meaning (parameters := values) resolved clocked known (fun _ => clean) covered ready
  have plain : selected.sources.all (!·.source.isSubquery) = true := by
    simp only [Resolved.Query.coveredWith, Bool.and_eq_true] at covered
    exact covered.2
  have each : ∀ result, ((output = .rows result ∨
        ∃ choices, output = .oneOf choices ∧ result ∈ choices) ∨
      runScriptPermits runContext ctx.clock ctx.index ctx.connection statement values result) →
      ∀ xs, result.arrange xs → post (.ok xs) (ctx.next output (.rows xs) ctx.connection) := by
    intro result holds xs arranged
    obtain ⟨meant, meaning, rfl⟩ := (admits result).mp holds
    obtain ⟨⟨empty, simple⟩, _⟩ := Bool.and_eq_true_iff.mp covered |>.imp_left Bool.and_eq_true_iff.mp
    have noBodies := List.isEmpty_iff.mp empty
    subst nested
    have cleanAll : [selected].all Resolved.Query.withoutExpressionSubqueries = true := by
      simp [clean]
    rw [Resolved.Query.meaning_iff (Option.isNone_iff_eq_none.mp simple) plain cleanAll found _
      rfl] at meaning
    have valid := reached meant meaning xs (by rw [← Bags.Ranked.arrange_canon]; exact arranged)
    simpa only [step, RunStep.output] using valid
  refine Sql.check_query_select isStatement isSelect ⟨_, _, _, step⟩ fun chosen choice => ?_
  simp only [step, RunStep.output] at choice ⊢
  rcases shows with rfl | rfl | ⟨rest, rfl⟩
  · cases chosen with
    | rows xs => exact each first (.inl (.inl rfl)) xs choice
    | done | error => contradiction
  · cases chosen with
    | rows xs =>
      rcases choice with arr | ⟨r, permitted, arr⟩
      · exact each first (.inr (runScriptPermits_of_output (by
          intro q subs after h _
          rw [resolved] at h
          cases h
          exact clean) (by rw [step]; rfl))) xs arr
      · exact each r (.inr permitted) xs arr
    | done | error => contradiction
  · cases chosen with
    | rows xs =>
      obtain ⟨r, mem, arr⟩ := choice
      exact each r (.inl (.inr ⟨_, rfl, mem⟩)) xs arr
    | done | error => contradiction

/-! The check of a read whose step gives the rows of one result ({lit}`Output.rows`): the program
continues with these rows and no other output. At a concrete context evaluation gives the output,
so {lit}`sql_run` reads a later read after a permitted read with this rule. -/

/-- For a SELECT producing a single ranking it suffices to check every
arrangement. Proof sketch: invert the descriptor, which permits row replies only. -/
theorem Sql.check_query_of_rows {ctx : ExecutionContext} {script : Script}
    {one : script.statements.length = 1} {statement : Syntax.Statement} {values : List Value}
    {columns source joins filter groupBy orderBy limit offset subqueries having distinct compound}
    {result : Bags.Ranked (List Value)}
    {post : Except Nat (List (List Value)) → ExecutionContext → Prop}
    (isStatement : script.statements = [(statement, values)])
    (isSelect : statement = .select columns source joins filter groupBy orderBy limit offset
      subqueries having distinct compound)
    (output : (runScriptStep runContext ctx.clock ctx.index ctx.connection statement
      values).output = .rows result)
    (reached : ∀ xs, result.arrange xs → post (.ok xs) (ctx.next (.rows result) (.rows xs) ctx.connection)) :
    (query script one).check post ctx := by
  obtain ⟨next, others, step⟩ : ∃ next others,
      runScriptStep runContext ctx.clock ctx.index ctx.connection statement values =
        .continued (.rows result) next others := by
    revert output
    cases runScriptStep runContext ctx.clock ctx.index ctx.connection statement values with
    | ended _ => simp [RunStep.output]
    | continued out next others => intro equal; cases equal; exact ⟨next, others, rfl⟩
  refine Sql.check_query_select isStatement isSelect ⟨_, _, _, step⟩ fun chosen choice => ?_
  simp only [step, RunStep.output] at choice ⊢
  cases chosen with
  | rows xs => exact reached xs choice
  | done | error => contradiction

end Belay.Sqlite
