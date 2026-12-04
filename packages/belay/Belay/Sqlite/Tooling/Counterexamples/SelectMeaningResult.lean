import Belay.Sqlite.Programs.Claims.ReadyCatalogRule
import Belay.Sqlite.Programs.Scripts.RunResultSteps

set_option doc.verso true

namespace Belay.Sqlite

open Model

/-- For any ready covered query, every result of the statement step satisfies a property
if the canonical form of each result in the query meaning satisfies it. This includes the
sample of a permitted output. Proof sketch: {name}`runScriptStep_query_meaning` identifies
the results. At a permitted output, {name}`runScriptPermits_of_output` admits the sample. -/
theorem step_returnsResult_of_meaning {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {selected : Resolved.Query} {nested : List Resolved.Query}
    {after : ResolveState} {value : Int} {clock : Option Clock} {index : Nat}
    (resolved : resolveStatement runContext connection.resolveState statement =
      .ok (.query selected nested, after))
    (clocked : statementClock clock index (.query selected nested) = some value)
    (known : connection.state.counters.firstUnknown
      (Resolved.Statement.query selected nested).counterReads = none)
    (covered : selected.coveredWith nested = true)
    (ready : selected.readiness (connection.queryContextAt value parameters selected nested)
      connection.state.database = .noneFails)
    {property : Bags.Ranked (List Value) → Prop}
    (each : ∀ result, selected.meaning (connection.queryContextAt value parameters selected nested)
      connection.state.database none result → property result.canon) :
    (runScriptStep runContext clock index connection statement parameters).output.returnsResult
      (runScriptPermits runContext clock index connection statement parameters) property := by
  obtain ⟨output, next, others, step, ⟨sample, shows⟩, admits⟩ :=
    runScriptStep_query_meaning resolved clocked known covered ready
  have holds result (allowed : (output = .rows result ∨
      ∃ choices, output = .oneOf choices ∧ result ∈ choices) ∨
        runScriptPermits runContext clock index connection statement parameters result) :
      property result := by
    obtain ⟨meant, meaning, rfl⟩ := (admits result).mp allowed
    exact each meant meaning
  rw [step]
  rcases shows with rfl | rfl | ⟨rest, rfl⟩
  · exact holds sample (.inl (.inl rfl))
  · exact ⟨holds sample (.inr (runScriptPermits_of_output (by rw [step]; rfl))),
      fun result permitted => holds result (.inr permitted)⟩
  · exact ⟨List.cons_ne_nil _ _, fun result member =>
      holds result (.inl (.inr ⟨_, rfl, member⟩))⟩

/-- Suppose a single SELECT resolves on a shared catalog to a calm query of one table.
Its window is literal and its overflow test on the scan gives {lean}`some false`. Then its
run satisfies any ranked result property that holds for the canonical form of every result
in the block meaning on the scan. Use a property on arrangements to check every output list.
Proof sketch: {name}`Connection.readyRead_of_catalog` supplies the resolution and readiness.
Apply {name}`step_returnsResult_of_meaning` and substitute the scanned source. -/
theorem Run.query_returns_ready_catalog {script : Script} {one : script.statements.length = 1}
    {statement : Syntax.Statement} {parameters : List Value}
    (head : script.statements = [(statement, parameters)])
    (select : statement.asQuery?.isSome = true) {db : Database} {env : Env} {catalog : Database}
    (schema : db.HasCatalog catalog) {selected : Resolved.Query} {after : ResolveState}
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState statement =
      .ok (.query selected [], after))
    {position : Nat} {shape : CatalogTable} (sources : selected.sources = [.first position])
    (present : catalog.raw.catalog.tableAt position = some shape)
    (calm : (Resolved.Statement.query selected []).Calm) (single : selected.compound = none)
    (limitParameter : selected.limitParameter = none)
    (offsetParameter : selected.offsetParameter = none)
    (noOverflow : selected.overflowOutcome (Resolved.EvalContext.bound parameters)
      (db.scanAt position) = some false) {property : Bags.Ranked (List Value) → Prop}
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
  apply step_returnsResult_of_meaning resolvedHere (by simp [statementClock, calm.readsClock])
    ready.known covered ready.readiness
  intro result meaning
  rw [context] at meaning
  exact each result ((Resolved.Query.meaning_iff (by rw [sources]; rfl)
    found result).mp meaning)

end Belay.Sqlite
