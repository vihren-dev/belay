module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Steps.NestedBlockCompleteLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCompoundCompleteLaws
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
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

/-! Choose independent certificates for each permitted child and sibling ranking. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Each selection from the forest has a certificate with valid choices. Where its inputs
supply a ranking, the certificate gives the selected ranking. Induction chooses the
certificates for children and siblings independently. A supplied stack gives each child
its next context. At an exhausted stack, each child selects the empty ranking. -/
theorem Occurrences.complete (ctx : EvalContext) (db : Database) (initial : Option Database)
    (t : Occurrences) (outer : Option (List Value)) (rs : List (Ranked (List Value)))
    {below : Option (List EvalContext)}
    (selected : ((t.meanings ctx db initial outer below).mapM id : ND _) rs) :
    ∃ c : t.Cert, ((t.run ctx db initial c outer below).mapM represents : ND _) rs := by
  induction t generalizing ctx outer below rs with
  | nil => exact ⟨(), selected⟩
  | cons q cs ss children siblings =>
    simp only [meanings] at selected
    obtain ⟨r, tail, rfl, head, hs⟩ := (select_cons_iff ..).mp selected
    obtain ⟨s, rest⟩ := siblings ctx outer tail hs
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let runs (a : cs.Cert) := match below with
      | none => cs.run ctx db initial a (some cells) none
      | some [] => cs.queries.map fun _ => some ({} : NestedResult)
      | some (next :: rest) => cs.run next db initial a (some cells) (some rest)
    let meanings := match below with
      | none => cs.meanings ctx db initial (some cells) none
      | some [] => cs.queries.map fun _ => (pure [] : ND (Ranked (List Value)))
      | some (next :: rest) => cs.meanings next db initial (some cells) (some rest)
    have zipped (a : cs.Cert) : (cs.queries.zip (runs a)).map Prod.snd = runs a := by
      cases below with
      | none => exact zip_run ..
      | some ls => cases ls <;> simp [runs, List.map_snd_zip, run_length]
    have realize (rs) (sel : (meanings.mapM id : ND _) rs) :
        ∃ a : cs.Cert, ((runs a).mapM represents : ND _) rs := by
      cases below with
      | none => exact children ctx (some cells) rs sel
      | some ls =>
        cases ls with
        | cons next rest => exact children next (some cells) rs sel
        | nil =>
          refine ⟨cs.sample, ?_⟩
          simp only [runs, meanings] at *
          generalize cs.queries = qs at sel ⊢
          induction qs generalizing rs with
          | nil => exact sel
          | cons _ qs ih =>
            obtain ⟨r, tail, rfl, hr, ht⟩ := (select_cons_iff ..).mp sel
            change r = [] at hr
            subst r
            exact (select_cons_iff ..).mpr ⟨_, _, rfl, by simp [represents, NestedResult.ranked],
              ih tail ht⟩
    let seed : SourceRows :=
      { rows := [cells], width := cells.length, outer := cells, fault := .none }
    simp only [id_eq] at head
    cases h : q.compound with
    | some cmp =>
      rw [h] at head
      cases q
      cases h
      obtain ⟨a, block, ops, chosen⟩ := cmp.occurrence_complete ctx _ cells _ _ head runs
        realize below.isSome
      exact ⟨((block, ops), a, s), (select_cons_iff ..).mpr ⟨r, tail, rfl, chosen, rest⟩⟩
    | none =>
      rw [h] at head
      obtain ⟨a, block, chosen⟩ := Query.blockOccurrence_complete ctx db initial h seed _ _ head
        (fun a => cs.queries.zip (runs a)) cs.sample (by
          intro ranks allowed
          simpa only [zipped] using realize ranks allowed) below.isSome
      refine ⟨((block, CompoundChoices.sample _), a, s), (select_cons_iff ..).mpr ?_⟩
      cases q
      cases h
      exact ⟨r, tail, rfl, chosen, rest⟩


end Belay.Sqlite.Model.Resolved
