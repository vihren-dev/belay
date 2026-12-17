module

import all Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionRootReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedForestCompleteLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
public import Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! Structural witnesses give completeness for roots with no expression readers. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- For one occurrence with any children and context stack, every ranking its clauses
permit has a structural certificate. When the run exists, its choices are valid. When
it also has a ranking, it gives the permitted ranking. Apply {name}`Occurrences.complete`
to the singleton list of requested rankings. -/
theorem Occurrences.complete_head {q cs} (ctx : EvalContext) (db : Database)
    (initial : Option Database) (outer : Option (List Value)) (below : Option (List EvalContext))
    {rank : Ranked (List Value)}
    (allowed : ∃ m ∈ (Occurrences.cons q cs .nil).meanings ctx db initial outer below, m rank) :
    ∃ c, represents (((Occurrences.cons q cs .nil).run ctx db initial c outer below).head?.join)
      rank := by
  obtain ⟨m, hm, sel⟩ := allowed
  let tree := Occurrences.cons q cs .nil
  have selected : ((tree.meanings ctx db initial outer below).mapM id : ND _) [rank] := by
    apply (select_cons_iff ..).mpr
    simp only [Occurrences.meanings, List.mem_singleton] at hm
    subst m
    exact ⟨rank, [], rfl, sel, rfl⟩
  obtain ⟨c, ok⟩ := tree.complete ctx db initial outer [rank] selected
  obtain ⟨r, _, eqs, rep, _⟩ := (select_cons_iff ..).mp ok
  cases eqs
  exact ⟨c, rep⟩

/-- If readiness gives a successful ending, every valid certificate gives a ranking and
ends successfully. Specialize {name}`ExpressionRoot.readiness_run` to {name}`RunEnd.done`. -/
theorem ExpressionRoot.allSucceed_of_readiness {q : Query} (p : ExpressionRoot q)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (ready : p.readiness base db initial = some .done) : p.AllSucceed base db initial := by
  intro c valid
  obtain ⟨r, ran, done_, ranked⟩ := p.readiness_run base db initial ready (by intro h; cases h) c valid
  exact ⟨r, ran, ranked rfl, done_⟩

/-- Suppose the root has no expression bodies, the context has no aggregate values,
and every valid certificate succeeds. Every permitted ranking has a valid certificate. The run
ends successfully and gives exactly the requested ranking. Apply
{name}`Occurrences.complete_head` with an empty expression table.
Its structural choices are valid even before applying success. -/
theorem ExpressionRoot.complete_without_readers {q : Query} (p : ExpressionRoot q)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (plain : p.expansion.bodies = []) (fresh : base.aggregates = [])
    (succeeds : p.AllSucceed base db initial) {rank : Ranked (List Value)}
    (allowed : p.meaning base db initial rank) :
    ∃ c r, p.Valid base db initial c ∧ p.run base db initial c = some r ∧
      r.ending = .done ∧ r.hasRanking = true ∧ r.ranked = rank := by
  simp only [meaning, plain, fresh, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at allowed
  obtain ⟨a, picked⟩ := Occurrences.complete_head base db initial none none allowed
  let c : p.Cert := (a, [])
  have represented : represents (p.run base db initial c) rank := by
    rw [p.run_without_readers base db initial c plain fresh]
    exact picked
  have valid : p.Valid base db initial c := ⟨ExpressionTable.valid_nil ..,
    by rw [Option.all_eq_true]; exact fun r hr => (represented r hr).1⟩
  obtain ⟨r, ran, ranked, done_⟩ := succeeds c valid
  exact ⟨c, r, valid, ran, done_, ranked, (represented r ran).2 ranked⟩

end Belay.Sqlite.Model.Resolved
