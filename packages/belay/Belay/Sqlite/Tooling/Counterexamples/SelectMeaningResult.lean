import Belay.Sqlite.Programs.Claims.ReadyCatalogRule
import Belay.Sqlite.Programs.Scripts.RunResultSteps

set_option doc.verso true

namespace Belay.Sqlite

open Model Model.Resolved

/-- For any database, environment and script with one SELECT, assume:
* The database shares the supplied catalog. The statement resolves on that catalog to a calm query
  without subqueries or a compound.
* The only source is the table at the given catalog position. The window has literal bounds.
* The overflow test gives {lean}`some false` on the scan with the bound parameters.
* The property holds for the canonical form of every ranked result in the block meaning on the bag
  of the scan in that context.

Then the run returns a result with the property ({name}`Run.returnsResult`). This covers the
sample and every admitted result of a permitted output. Proof sketch:
{name}`Connection.readyRead_of_catalog` supplies resolution and readiness.
{name}`runScriptStep_query_meaning` identifies each listed or admitted result with a canonical
block result, and {name}`runScriptPermits_of_output` includes the permitted sample. -/
theorem Run.query_returns_ready_catalog {script : Script} {one : script.statements.length = 1}
    {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)] := by rfl)
    (select : statement.asQuery?.isSome = true := by rfl) {db catalog : Database} {env : Env}
    (schema : db.HasCatalog catalog) {selected : Resolved.Query} {after : ResolveState}
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState statement =
      .ok (.query selected [], after) := by rfl)
    {position : Nat} {shape : CatalogTable}
    (sources : selected.sources = [.first position] := by rfl)
    (present : catalog.raw.catalog.tableAt position = some shape := by rfl)
    (calm : (Statement.query selected []).Calm := by
      unfold Belay.Sqlite.Model.Resolved.Statement.Calm
      decide)
    (single : selected.compound = none := by rfl)
    (limitParameter : selected.limitParameter = none := by rfl)
    (offsetParameter : selected.offsetParameter = none := by rfl)
    (noOverflow : selected.overflowOutcome (Resolved.EvalContext.bound parameters)
      (db.scanAt position) = some false := by
        exact Belay.Sqlite.Model.Resolved.Query.overflowOutcome_of_sumFree rfl _)
    (clean : selected.withoutExpressionSubqueries = true := by rfl)
    {property : Bags.Ranked ResultRow → Prop}
    (each : ∀ meant, selected.meaningOn (Resolved.EvalContext.bound parameters)
      (Bags.Bag.ofList (db.scanAt position)) meant → property meant.canon) :
    (db.run (query script one) env).returnsResult property := by
  have found := Database.source_first_of_catalog schema present sources
    (Resolved.EvalContext.bound parameters)
  have covered : selected.coveredWith [] = true := by
    simp [Resolved.Query.coveredWith, single, sources, Resolved.QuerySource.first]; rfl
  obtain ⟨_, resolvedHere, context, ready⟩ := Connection.readyRead_of_catalog
    (connection := db.raw.connection env.counters) (catalog := catalog) schema select resolved
    calm covered (Resolved.Query.bindWindow_literal parameters selected limitParameter
      offsetParameter) found (by simp) noOverflow
  rw [Run.query_returnsResult_iff one]
  have entry : script.statements[0]'(by rw [one]; decide) = (statement, parameters) := by
    simp [head]
  rw [entry]
  obtain ⟨output, next, others, step, ⟨sample, shows⟩, admits⟩ :=
    runScriptStep_query_meaning resolvedHere (by simp [statementClock, calm.readsClock])
      ready.known (fun _ => clean) covered ready.readiness (index := 0) (clock := env.clock)
  have holds result (allowed : (output = .rows result ∨
      ∃ choices, output = .oneOf choices ∧ result ∈ choices) ∨
      runScriptPermits runContext env.clock 0 (db.raw.connection env.counters)
        statement parameters result) : property result := by
    obtain ⟨meant, meaning, rfl⟩ := (admits result).mp allowed
    rw [context] at meaning
    exact each meant ((Resolved.Query.meaning_iff single (by rw [sources]; rfl) (by simp [clean]) found meant).mp meaning)
  rw [step]
  rcases shows with rfl | rfl | ⟨rest, rfl⟩
  · exact holds sample (.inl (.inl rfl))
  · exact ⟨holds sample (.inr (runScriptPermits_of_output (by
        intro q subs after h _
        rw [resolvedHere] at h
        cases h
        exact clean) (by rw [step]; rfl))),
      fun result permitted => holds result (.inr permitted)⟩
  · exact ⟨List.cons_ne_nil _ _, fun result member =>
      holds result (.inl (.inr ⟨_, rfl, member⟩))⟩

end Belay.Sqlite
