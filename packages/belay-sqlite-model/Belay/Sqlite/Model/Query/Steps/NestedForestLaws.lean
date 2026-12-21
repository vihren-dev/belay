module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockCompleteLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockSoundLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCompoundCompleteLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCompoundSoundLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! Lift the local block and compound laws to the ordered forest of occurrences. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Running a forest gives one answer per sibling, including missing answers. Each cons
returns a head and recurses on the sibling list. -/
theorem Occurrences.run_length (ctx : EvalContext) (db : Database) (initial : Option Database)
    (t : Occurrences) (c : t.Cert) (outer : Option (List Value))
    (below : Option (List EvalContext) := none) :
    (t.run ctx db initial c outer below).length = t.queries.length := by
  induction t with
  | nil => rfl
  | cons q cs ss _ ih => simp only [run, queries, List.length_cons, ih]

/-- Attaching the query at each child position preserves all answers, including missing ones.
The structural run supplies one answer per query. -/
theorem Occurrences.zip_run (ctx : EvalContext) (db : Database) (initial : Option Database)
    (t : Occurrences) (c : t.Cert) (outer : Option (List Value))
    (below : Option (List EvalContext) := none) :
    (t.queries.zip (t.run ctx db initial c outer below)).map Prod.snd =
      t.run ctx db initial c outer below := by
  simp [List.map_snd_zip, run_length]

/-- For every forest and lower stack, absent, exhausted or nonempty, suppose every run
result is valid and supplies a ranking. The meanings at that stack permit the selected
rankings in sibling order. Induct on the forest. The exhausted stack supplies empty rankings
that its child meanings permit. At each ranked node {name}`Query.runBlockOccurrences_of_ranked`
or {name}`Compound.runOccurrences_of_ranked` gives the plain result for the local law. -/
theorem Occurrences.sound (ctx : EvalContext) (db : Database) (initial : Option Database)
    (t : Occurrences) (c : t.Cert) (outer : Option (List Value))
    {below : Option (List EvalContext)}
    (ready : (t.run ctx db initial c outer below).all resultReady = true) :
    ((t.meanings ctx db initial outer below).mapM id : ND _)
      ((t.run ctx db initial c outer below).map resultRank) := by
  induction t generalizing ctx outer below with
  | nil => rfl
  | cons q cs ss ih rest =>
    simp only [run, List.all_cons, Bool.and_eq_true] at ready
    simp only [meanings, run, List.map_cons]
    apply (select_cons_iff ..).mpr
    refine ⟨_, _, rfl, ?_, rest _ _ _ ready.2⟩
    have head := ready.1
    unfold resultReady at head
    have extract {a : Option NestedResult} (h : a.any (fun r => r.valid && r.hasRanking) = true) :
        ∃ r, a = some r ∧ (r.valid && r.hasRanking) = true := by cases a <;> simp_all
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let runs := match below with
      | none => cs.run ctx db initial c.2.1 (some cells) none
      | some [] => cs.queries.map fun _ => some ({} : NestedResult)
      | some (next :: lower) => cs.run next db initial c.2.1 (some cells) (some lower)
    let meanings := match below with
      | none => cs.meanings ctx db initial (some cells) none
      | some [] => cs.queries.map fun _ => (pure [] : ND (Ranked (List Value)))
      | some (next :: lower) => cs.meanings next db initial (some cells) (some lower)
    have length : runs.length = cs.queries.length := by
      cases below with
      | none => exact run_length ..
      | some lower => cases lower <;> simp [runs, run_length]
    have zipped : (cs.queries.zip runs).map Prod.snd = runs := by
      simp [List.map_snd_zip, length]
    have children (good : runs.all resultReady = true) :
        (meanings.mapM id : ND _) (runs.map resultRank) := by
      cases below with
      | none => exact ih _ _ _ good
      | some lower =>
        cases lower with
        | cons => exact ih _ _ _ good
        | nil =>
          simp only [meanings, runs, List.map_map]
          induction cs.queries with
          | nil => rfl
          | cons _ _ tail => exact (select_cons_iff ..).mpr ⟨_, _, rfl, rfl, tail⟩
    split at head
    · rename_i hq
      simp only [hq, id_eq]
      obtain ⟨r, hr, good⟩ := extract head
      simp only [resultRank, hr, Option.map_some, Option.getD_some]
      have plain := match flag : below.isSome with
        | false => by simpa only [flag] using hr
        | true => Query.runBlockOccurrences_of_ranked _ _ _ _ _ _ _
            (by simpa only [flag] using hr) (Bool.and_eq_true_iff.mp good).2
      apply Query.blockOccurrence_sound ctx db initial hq _ _ _ _ _ r plain
        (Bool.and_eq_true_iff.mp good).1 (Bool.and_eq_true_iff.mp good).2
      intro readyCs
      change ((cs.queries.zip runs).map Prod.snd).all resultReady = true at readyCs
      rw [zipped] at readyCs
      change (meanings.mapM id : ND _) ((cs.queries.zip runs).map (resultRank ∘ Prod.snd))
      rw [← List.map_map, zipped]
      exact children readyCs
    · rename_i cmp hq
      cases q
      cases hq
      simp only [id_eq]
      obtain ⟨r, hr, good⟩ := extract head
      simp only [resultRank, hr, Option.map_some, Option.getD_some]
      have plain := match flag : below.isSome with
        | false => by simpa only [flag] using hr
        | true => Compound.runOccurrences_of_ranked _ _ _ _ _ _ _
            (by simpa only [flag] using hr) (Bool.and_eq_true_iff.mp good).2
      exact cmp.occurrence_sound ctx _ _ _ _ _ _ children r plain
        (Bool.and_eq_true_iff.mp good).1 (Bool.and_eq_true_iff.mp good).2

end Belay.Sqlite.Model.Resolved
