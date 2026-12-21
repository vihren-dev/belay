module

import all Belay.Sqlite.Model.Query.Calm.SingleRanking
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Steps.BlockListable
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundListingLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRootLaws
import all Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Calm.SingleRanking
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! The rankings from the block certainty tests describe all choices of the linked tree. -/

namespace Belay.Sqlite.Model
open Bags

namespace Resolved

/-- For a noncompound query, suppose the child meanings select exactly the ranking list
whenever the child test returns one. Then a successful block test describes all its
choices. Apply the join law on the actual source
rows and the block listing law on the bound window. A zero window skips the joins. -/
private theorem Query.onlyBlockRanking_eq (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q : Query) (block : q.compound = none) (seed : SourceRows)
    (uses : List (Query × Option NestedResult)) (ms : List (ND (Ranked (List Value))))
    (children : Unit → Option (List (Ranked (List Value))))
    (correct : ∀ rs, children () = some rs → (ms.mapM id : ND _) = pure rs)
    {r : Ranked (List Value)} (fixed : q.onlyBlockRanking ctx db initial seed uses children =
      some r) : q.blockOccurrenceMeaning ctx db initial seed.toBag ms = pure r := by
  unfold onlyBlockRanking at fixed
  unfold blockOccurrenceMeaning
  split at fixed <;> rename_i skip
  · cases fixed; simp [skip]
  simp only [skip]
  obtain ⟨ranks, hc, fixed⟩ := Option.bind_eq_some_iff.mp fixed
  split at fixed <;> try contradiction
  rename_i same
  obtain ⟨joined, hj, fixed⟩ := Option.bind_eq_some_iff.mp fixed
  cases joined with
  | error _ => contradiction
  | ok src =>
    obtain ⟨bound, hb, fixed⟩ := Option.bind_eq_some_iff.mp fixed
    split at fixed <;> try contradiction
    rename_i certain
    have join : joinMeanings ctx db initial q.sources ranks seed.toBag = pure src.toBag :=
      ND.ext (q.joinMeanings_iff ctx db initial q.sources uses ranks seed src
        (by simp at same; exact same) hj)
    have window := Query.blockMeaning_of_listable (Query.bound_simple hb block)
      (by obtain ⟨_, _, rfl⟩ := Query.bindWindow_some _ _ _ hb; rfl) certain
    rw [correct ranks hc, pure_bind, join, pure_bind]
    exact ND.ext fun _ => by simp [Query.meaningOn, hb, SourceRows.toBag, window,
      Ranked.window_of_certainWindow _ _ _ fixed]

/-- If the block tests on a forest return a list of rankings, choosing from every sibling
meaning with the supplied context stack gives exactly that list. Induct on the children
and siblings. For each block,
the fixed child rankings determine the source bag. Block listing and the window law
then fix the block ranking. A zero window can skip its children. -/
theorem Occurrences.meanings_of_onlyRankings (ctx : EvalContext) (db : Database)
    (initial : Option Database) (t : Occurrences) (outer : Option (List Value))
    {rs : List (Ranked (List Value))} {below : Option (List EvalContext)}
    (fixed : t.onlyRankings ctx db initial outer below = some rs) :
    ((t.meanings ctx db initial outer below).mapM id : ND _) = pure rs := by
  induction t generalizing ctx below outer rs with
  | nil => cases fixed; rfl
  | cons q cs ss children siblings =>
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let seed : SourceRows := ⟨[cells],cells.length,.none,cells⟩
    let next := (below.bind List.head?).getD ctx
    let uses := cs.queries.zip (match below with
      | some [] => cs.queries.map fun _ => some {}
      | _ => cs.run next db initial cs.sample (some cells) (below.map List.tail))
    let ms := match below with
      | none => cs.meanings ctx db initial (some cells)
      | some [] => cs.queries.map fun _ => pure []
      | some (c :: tail) => cs.meanings c db initial (some cells) (some tail)
    let fixedChildren := fun _ : Unit => match below with
      | some [] => some (cs.queries.map fun _ => [])
      | _ => cs.onlyRankings next db initial (some cells) (below.map List.tail)
    have pick (rs) (hc : fixedChildren () = some rs) : (ms.mapM id : ND _) = pure rs := by
      cases below with
      | none => exact children _ _ hc
      | some ls =>
        cases ls with
        | cons c tail => exact children _ _ hc
        | nil =>
          change some _ = some rs at hc
          cases hc
          change ((cs.queries.map fun _ => pure []).mapM id : ND _) = _
          induction cs.queries <;> simp [*, List.mapM_cons]
    cases block : q.compound with
    | some cmp =>
      simp only [onlyRankings, block] at fixed
      obtain ⟨ranks, hc, fixed⟩ := Option.bind_eq_some_iff.mp fixed
      obtain ⟨r, hr, fixed⟩ := Option.bind_eq_some_iff.mp fixed
      obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp fixed
      cases eq
      have head := cmp.meaning_of_onlyRanking ctx q cells ms ranks (pick ranks hc) hr
      simp only [meanings, block, List.mapM_cons, id_eq]
      change (cmp.occurrenceMeaning ctx q cells ms >>= fun a =>
        (ss.meanings ctx db initial outer below).mapM id >>= fun b => pure (a :: b)) = _
      rw [head, siblings _ _ ht, pure_bind, pure_bind]
    | none =>
      simp only [onlyRankings, block] at fixed
      obtain ⟨r, hr, fixed⟩ := Option.bind_eq_some_iff.mp fixed
      obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp fixed
      cases eq
      have head := q.onlyBlockRanking_eq ctx db initial block seed uses ms fixedChildren pick hr
      simp only [meanings, block, List.mapM_cons, id_eq]
      change (q.blockOccurrenceMeaning ctx db initial seed.toBag ms >>= fun a =>
        (ss.meanings ctx db initial outer below).mapM id >>= fun b => pure (a :: b)) = _
      rw [head, siblings _ _ ht, pure_bind, pure_bind]

/-- If the linked test returns a ranking, the meaning permits exactly that ranking.
Selecting a singleton forest selects its root. -/
theorem LinkedRoot.meaning_of_onlyRanking {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) {r : Ranked (List Value)}
    (listed : root.onlyRanking ctx db initial = some r) : root.meaning ctx db initial = pure r := by
  obtain ⟨rs, fixed, listed⟩ := Option.bind_eq_some_iff.mp listed
  cases rs with
  | nil => contradiction
  | cons a rest =>
    cases rest <;> cases listed
    exact ND.ext fun out => by
      rw [root.select_iff, root.tree.meanings_of_onlyRankings _ _ _ _ fixed]
      simp [ND.pure_apply]

/-- Whenever the linked test lists one ranking and the sample supplies ranking inputs,
the listed ranking is the sample ranking. The sample is valid, so soundness puts it in
the singleton meaning. -/
theorem LinkedRoot.onlyRanking_sample {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) {r : Ranked (List Value)} {result : NestedResult}
    (listed : root.onlyRanking ctx db initial = some r)
    (sample : root.run ctx db initial root.tree.sample = some result)
    (inputs : result.hasRanking = true) : result.ranked = r := by
  have allowed := root.sound ctx db initial _ result sample
    ((Occurrences.valid_iff ..).mp (root.tree.valid_sample ctx db initial none)) inputs
  rwa [root.meaning_of_onlyRanking _ _ _ listed] at allowed

end Resolved
end Belay.Sqlite.Model
