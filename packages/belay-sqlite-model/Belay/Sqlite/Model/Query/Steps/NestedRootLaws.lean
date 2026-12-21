module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedForestCompleteLaws
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! The forest laws specialize to one linked SELECT. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- If {name}`Query.readerRoot?` selects no root for the flat list in this context, the
database meaning permits exactly the rankings of this linked root.
Two expansions of the same list have identical children. -/
theorem LinkedRoot.queryMeaning_iff {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (rank : Ranked (List Value))
    (structural : q.readerRoot? root.subs ctx = none := by rfl) :
    q.meaning ctx db initial root.subs rank ↔ root.meaning ctx db initial rank := by
  rw [Query.meaning, structural]
  constructor
  · rintro ⟨other, same, allowed⟩
    cases root with
    | mk subs children linked clean =>
      cases other with
      | mk list cs aligned free =>
        cases same
        have eqs := (Occurrences.cons.inj (Option.some.inj (linked.symm.trans aligned))).2.1
        cases eqs
        exact allowed
  · exact fun h => ⟨root, rfl, h⟩

/-- The linked forest runs exactly its root at the top level, even on a failed lookup.
The sibling list of the root is empty. -/
theorem LinkedRoot.run_singleton {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : root.tree.Cert) :
    root.tree.run ctx db initial c none = [root.run ctx db initial c] := by
  simp only [run, Occurrences.run, List.head?_cons, Option.join_some]

/-- Selection of the root ranking is selection of the singleton ranking list in its forest.
Expand the head bind and the empty tail bind. -/
theorem LinkedRoot.select_iff {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (r : Ranked (List Value)) :
    root.meaning ctx db initial r ↔
      ((root.tree.meanings ctx db initial none).mapM id : ND _) [r] := by
  simp only [LinkedRoot.meaning, Occurrences.meanings, List.mem_singleton,
    select_cons_iff, List.mapM_nil, ND.pure_apply, id_eq, List.cons.injEq]
  simp
  constructor
  · exact fun h => ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, h⟩
    exact h

/-- The relation permits the ranking of every valid root run that supplies all its inputs.
The forest soundness law gives the singleton ranking. -/
theorem LinkedRoot.sound {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (c : root.tree.Cert) (r : NestedResult)
    (ran : root.run ctx db initial c = some r)
    (valid : root.tree.Valid ctx db initial c none) (inputs : r.hasRanking = true) :
    root.meaning ctx db initial r.ranked := by
  have v := valid _ (by rw [root.run_singleton]; exact List.mem_singleton_self _) r ran
  have good : (root.tree.run ctx db initial c none).all resultReady = true := by
    simp [root.run_singleton, ran, resultReady, inputs, v]
  have selected := root.tree.sound ctx db initial c none good
  apply (root.select_iff ..).mpr
  simpa [root.run_singleton, ran, resultRank] using selected

/-- If the meaning permits a ranking and each valid certificate has a successful run with
ranking inputs, some valid certificate has a successful run with exactly this ranking.
The forest completeness law selects the choices. Apply the premise to those choices. -/
theorem LinkedRoot.complete {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (rank : Ranked (List Value))
    (allowed : root.meaning ctx db initial rank)
    (succeeds : ∀ c, root.tree.Valid ctx db initial c none →
      ∃ r, root.run ctx db initial c = some r ∧ r.ending = .done ∧ r.hasRanking = true) :
    ∃ c r, root.tree.Valid ctx db initial c none ∧ root.run ctx db initial c = some r ∧
      r.ending = .done ∧ r.hasRanking = true ∧ r.ranked = rank := by
  obtain ⟨c, picked⟩ := root.tree.complete ctx db initial none [rank]
    ((root.select_iff ..).mp allowed)
  rw [root.run_singleton] at picked
  obtain ⟨_, _, eqs, rep, _⟩ := (select_cons_iff ..).mp picked
  cases eqs
  have v : root.tree.Valid ctx db initial c none := by
    intro o member r hr
    rw [root.run_singleton, List.mem_singleton] at member
    subst o
    exact (rep r hr).1
  obtain ⟨r, ran, done_, inputs⟩ := succeeds c v
  exact ⟨c, r, v, ran, done_, inputs, (rep r ran).2 inputs⟩

/-- The default rows arrange a permitted ranking whenever the default run supplies its
ranking inputs. Its choices pass by the sample law. Each selected group arranges its bag. -/
theorem LinkedRoot.sample {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (r : NestedResult)
    (ran : root.run ctx db initial root.tree.sample = some r) (inputs : r.hasRanking = true) :
    ∃ rank, root.meaning ctx db initial rank ∧ rank.arrange r.groups.flatten :=
  ⟨_, root.sound ctx db initial _ r ran
    ((Occurrences.valid_iff ..).mp (root.tree.valid_sample ctx db initial none)) inputs,
    Ranked.arrange_map_ofList _⟩

end Belay.Sqlite.Model.Resolved
