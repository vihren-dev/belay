import Belay.Sqlite.Programs.Claims.ReadStepRule

set_option doc.verso true

/-! The check of a read whose step gives the rows of one result ({lit}`Output.rows`): the program
continues with these rows and no other output. At a concrete context evaluation gives the output,
so {lit}`sql_run` reads a later read after a permitted read with this rule. -/

namespace Belay.Sqlite
open Model

/-- For every context, script of one SELECT statement with its values, ranked result and post:
if the output of the step of the statement is {lit}`Output.rows result`, and the post holds for
the rows of the result in the order of its sample ({name}`sampleRows`) at the context after the
step with that output and the connection of the start, then the program {name}`query` of the
script checks the post at the context. Proof sketch: the step continues with the output, and
{name}`OutputChoice` of {name}`Output.rows` permits only the output itself;
{name}`Sql.check_query_select` gives the rest. -/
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
    (reached : post (.ok (sampleRows result)) (ctx.next (.rows result) ctx.connection)) :
    (query script one).check post ctx := by
  obtain ⟨next, others, step⟩ : ∃ next others,
      runScriptStep runContext ctx.clock ctx.index ctx.connection statement values =
        .continued (.rows result) next others := by
    revert output
    cases runScriptStep runContext ctx.clock ctx.index ctx.connection statement values with
    | ended _ => simp [RunStep.output]
    | continued out next others => intro equal; cases equal; exact ⟨next, others, rfl⟩
  refine Sql.check_query_select isStatement isSelect ⟨_, _, _, step⟩ fun chosen choice => ?_
  rw [step] at choice
  rcases choice with rfl | absurd
  · exact reached
  · exact absurd.elim

end Belay.Sqlite
