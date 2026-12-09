import Belay.Sqlite.Programs.Claims.ReadyCatalogRule
import Belay.Sqlite.Programs.Claims.QuerySuccess

set_option doc.verso true

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every one-statement query script, parameter values and databases with the same catalog,
suppose the following conditions hold:
* Its SELECT statement resolves on the catalog to a calm query without subqueries or a compound.
* The only source is the table at a position where the catalog contains the given table shape.
* Neither LIMIT nor OFFSET is a parameter.
* The overflow test in the context of the values gives {lean}`some false` on the scanned rows
  at that position in the database ({name}`Database.scanAt`).

Then the script does not fail on that database ({name}`Fails`), and the test for an output that
ends the run gives false ({name}`Script.outputOn`, {name}`Output.endsRun`).
Proof sketch: {name}`Connection.readyRead_of_catalog` gives the readiness on the connection of
{lit}`db`, so the step continues with an output that shows a result
({name}`runScriptStep_query_meaning`); such an output is no error and does not end the run
({name}`Output.Shows.isError_endsRun`). -/
theorem Script.outputOn_ready_catalog {script : Script} (query : script.isQuery = true)
    {statement : Syntax.Statement} {parameters : List Value}
    (isStatement : script.statements = [(statement, parameters)])
    (select : statement.asQuery?.isSome = true) {db catalog : Database}
    (schema : db.HasCatalog catalog) {selected : Resolved.Query} {after : ResolveState}
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState statement =
      .ok (.query selected [], after))
    {position : Nat} {shape : CatalogTable} (sources : selected.sources = [.first position])
    (present : catalog.raw.catalog.tableAt position = some shape)
    (calm : (Resolved.Statement.query selected []).Calm) (single : selected.compound = none)
    (limitParameter : selected.limitParameter = none)
    (offsetParameter : selected.offsetParameter = none)
    (noOverflow : selected.overflowOutcome (Resolved.EvalContext.bound parameters)
      (db.scanAt position) = some false)
    (clean : selected.withoutExpressionSubqueries = true := by rfl) :
    ¬ Fails script db query ∧ (script.outputOn db).any Output.endsRun = false := by
  have covered : selected.coveredWith [] = true := by
    simp [Resolved.Query.coveredWith, single, sources, Resolved.QuerySource.first]; rfl
  obtain ⟨_, resolvedHere, _, ready⟩ :=
    Connection.readyRead_of_catalog (connection := db.raw.connection) (catalog := catalog) schema
      select resolved calm covered
      (Resolved.Query.bindWindow_literal parameters selected limitParameter offsetParameter)
      (Database.source_first_of_catalog schema present sources _) (by simp) noOverflow
  obtain ⟨output, next, others, step, ⟨_, shows⟩, -⟩ :=
    runScriptStep_query_meaning (clock := none) (index := 0) resolvedHere
      (by simp [statementClock, calm.readsClock]) (calm.firstUnknown _) (fun _ => clean) covered ready.readiness
  obtain ⟨statement', values', one, found⟩ := Script.outputOn_isQuery query db
  rw [isStatement, List.cons.injEq, Prod.mk.injEq] at one
  obtain ⟨⟨rfl, rfl⟩, -⟩ := one
  rw [step] at found
  simp only [RunStep.output] at found
  have ⟨notError, notEnds⟩ := shows.isError_endsRun
  refine ⟨fun fails => ?_, by simp [found, notEnds]⟩
  rw [Fails, Script.returnsError_of_outputOn query found] at fails
  cases output <;> simp_all [Output.returnsError, Output.isError]

/-! The success rule of a calm SELECT over one table, over a catalog (ADR 0035, D9): when the read
meets the premises of {name}`Belay.Sqlite.Script.outputOn_ready_catalog`, its output neither
fails nor ends the run. This holds for listed and permitted results
({name}`Belay.Sqlite.Model.Output.permitted`). With
{name}`Belay.Sqlite.Succeeds.of_query` it gives the success of the read. -/

end Belay.Sqlite
