module

import Belay.Sqlite.Model.Expressions.EvaluationLaws
import all Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.PlainQueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryJoins
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions

public section

set_option doc.verso true

/-! Faults of a query source and its joins. -/

namespace Belay.Sqlite.Model

/-- For each context, database, initial database, source and source rows {lit}`state` whose fault
is not {lean}`Resolved.Fault.must`: the source rows after the join of the source
({name}`Resolved.QuerySource.join`), if any, have a fault that is not {lean}`Resolved.Fault.must`.
Proof sketch: only a {lit}`json_each` source changes the fault, to the join with
{lean}`Resolved.Fault.may`. -/
theorem Resolved.QuerySource.join_fault_ne_must {context : Resolved.EvalContext}
    {database : Database} {initial : Option Database} {state result : Resolved.SourceRows}
    {join : Resolved.QuerySource} (clean : state.fault ≠ .must)
    (joined : join.join context database initial state = some result) : result.fault ≠ .must := by
  unfold Resolved.QuerySource.join at joined
  split at joined
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp joined
    exact clean
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp joined
    exact clean
  · cases joined
    dsimp only
    split
    · exact Resolved.Fault.join_may_ne_must clean
    · exact clean
  · dsimp only at joined
    split at joined
    · cases joined
    · cases joined
      exact clean
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp joined
    exact clean

/-- For each context, query, database and initial database: the source rows that
{name}`Resolved.Query.source` gives have a fault that is not {lean}`Resolved.Fault.must`.
Proof sketch: induction on the sources from the start, whose fault is
{lean}`Resolved.Fault.none`, with {name}`Resolved.QuerySource.join_fault_ne_must`. -/
theorem Resolved.Query.source_fault_ne_must {context : Resolved.EvalContext} {query :
  Resolved.Query}
    {database : Database} {initial : Option Database} {source : Resolved.SourceRows}
    (found : query.source context database initial = some source) : source.fault ≠ .must := by
  unfold Resolved.Query.source at found
  suffices folds : ∀ (sources : List Resolved.QuerySource) (state : Resolved.SourceRows),
      state.fault ≠ .must →
      sources.foldlM (Resolved.QuerySource.join context database initial) state = some source →
      source.fault ≠ .must from folds _ _ (by decide) found
  intro sources
  induction sources with
  | nil =>
    intro state clean done
    cases done
    exact clean
  | cons join rest ih =>
    intro state clean done
    simp only [List.foldlM_cons, bind, Option.bind] at done
    cases joined : join.join context database initial state with
    | none => rw [joined] at done; cases done
    | some next =>
      rw [joined] at done
      exact ih next (Resolved.QuerySource.join_fault_ne_must clean joined) done

end Belay.Sqlite.Model
