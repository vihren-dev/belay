import Belay.Sqlite.Programs.Claims.ReadyCatalogRule
import Belay.Sqlite.Programs.Claims.QuerySuccess

set_option doc.verso true

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- Success rule of a ready read: for every query script of one SELECT statement with its values,
database {lit}`db`, database {lit}`catalog` whose catalog {lit}`db` has, query {lit}`selected`,
catalog position and catalog table {lit}`shape`, under the premises of
{name}`Connection.readyRead_of_catalog`, the script does not fail on {lit}`db` ({name}`Fails`),
and its output on {lit}`db` ({name}`Script.outputOn`) does not end the run
({name}`Output.endsRun`). The output can be a permitted result.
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
      (db.scanAt position) = some false) :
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
      (by simp [statementClock, calm.readsClock]) (calm.firstUnknown _) covered ready.readiness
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
has the premises of {name}`Belay.Sqlite.Script.outputOn_ready_catalog` above, which include an overflow test
that gives {lean}`some false`, the output of the read neither fails nor ends the run, whether the
model lists its results or gives a permitted result ({name}`Belay.Sqlite.Model.Output.permitted`).
With
{name}`Belay.Sqlite.Succeeds.of_query` it gives the success of the read. -/

end Belay.Sqlite
