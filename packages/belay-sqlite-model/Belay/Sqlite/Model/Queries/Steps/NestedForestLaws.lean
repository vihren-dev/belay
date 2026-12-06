import Belay.Sqlite.Model.Queries.Steps.NestedBlockComplete
import Belay.Sqlite.Model.Queries.Steps.NestedCompoundComplete

set_option doc.verso true

/-! Lift the local block and compound laws to the ordered forest of occurrences. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Running a forest gives one answer per sibling, including missing answers. Each cons
returns a head and recurses on the sibling list. -/
theorem Occurrences.run_length (ctx : EvalContext) (db : Database) (initial : Option Database)
    (t : Occurrences) (c : t.Cert) (outer : Option (List Value)) :
    (t.run ctx db initial c outer).length = t.queries.length := by
  induction t with
  | nil => rfl
  | cons q cs ss _ ih => simp only [run, queries, List.length_cons, ih]

/-- Attaching the query at each child position preserves all answers, including missing ones.
The structural run supplies one answer per query. -/
theorem Occurrences.zip_run (ctx : EvalContext) (db : Database) (initial : Option Database)
    (t : Occurrences) (c : t.Cert) (outer : Option (List Value)) :
    (t.queries.zip (t.run ctx db initial c outer)).map Prod.snd = t.run ctx db initial c outer := by
  simp [List.map_snd_zip, run_length]

/-- If all answers in a forest have valid choices and inputs that supply rankings, the
meaning permits their selected rankings in sibling order. Induction uses the local block
or compound law with the induction hypothesis for the children and then for the siblings. -/
theorem Occurrences.sound (ctx : EvalContext) (db : Database) (initial : Option Database)
    (t : Occurrences) (c : t.Cert) (outer : Option (List Value))
    (ready : (t.run ctx db initial c outer).all resultReady = true) :
    ((t.meanings ctx db initial outer).mapM id : ND _)
      ((t.run ctx db initial c outer).map resultRank) := by
  induction t generalizing outer with
  | nil => rfl
  | cons q cs ss ih rest =>
    simp only [run, List.all_cons, Bool.and_eq_true] at ready
    simp only [meanings, run, List.map_cons]
    apply (select_cons_iff ..).mpr
    refine ⟨_, _, rfl, ?_, rest _ _ ready.2⟩
    have head := ready.1
    unfold resultReady at head
    have extract {a : Option NestedResult} (h : a.any (fun r => r.valid && r.hasRanking) = true) :
        ∃ r, a = some r ∧ (r.valid && r.hasRanking) = true := by cases a <;> simp_all
    split at head
    · rename_i hq
      simp only [hq, id_eq]
      obtain ⟨r, hr, good⟩ := extract head
      simp only [resultRank, hr, Option.map_some, Option.getD_some]
      apply Query.blockOccurrence_sound ctx db initial hq _ _ _ _ _ r hr
        (Bool.and_eq_true_iff.mp good).1 (Bool.and_eq_true_iff.mp good).2
      intro readyCs
      rw [zip_run] at readyCs
      change (List.mapM id _ : ND _) (List.map (resultRank ∘ Prod.snd) _)
      rw [← List.map_map, zip_run]
      exact ih _ _ readyCs
    · rename_i cmp hq
      cases q
      cases hq
      simp only [id_eq]
      obtain ⟨r, hr, good⟩ := extract head
      simp only [resultRank, hr, Option.map_some, Option.getD_some]
      exact cmp.occurrence_sound ctx _ _ _ _ _ _ (ih _ _) r hr
        (Bool.and_eq_true_iff.mp good).1 (Bool.and_eq_true_iff.mp good).2

end Belay.Sqlite.Model.Resolved
