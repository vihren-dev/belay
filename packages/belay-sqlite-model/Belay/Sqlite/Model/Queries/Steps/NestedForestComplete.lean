import Belay.Sqlite.Model.Queries.Steps.NestedForestLaws

set_option doc.verso true

/-! Choose independent certificates for each permitted child and sibling ranking. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Each selection from the forest has a certificate with valid choices. Where its inputs
supply a ranking, the certificate gives the selected ranking. Induction chooses the
certificates for the children and siblings independently. -/
theorem Occurrences.complete (ctx : EvalContext) (db : Database) (initial : Option Database)
    (t : Occurrences) (outer : Option (List Value)) (rs : List (Ranked (List Value)))
    (selected : ((t.meanings ctx db initial outer).mapM id : ND _) rs) :
    ∃ c : t.Cert, ((t.run ctx db initial c outer).mapM represents : ND _) rs := by
  induction t generalizing outer rs with
  | nil => exact ⟨(), selected⟩
  | cons q cs ss children siblings =>
    simp only [meanings] at selected
    obtain ⟨r, tail, rfl, head, hs⟩ := (select_cons_iff ..).mp selected
    obtain ⟨s, rest⟩ := siblings outer tail hs
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let runs := fun a : cs.Cert => cs.run ctx db initial a (some cells)
    let seed : SourceRows :=
      { rows := [cells], width := cells.length, outer := cells, fault := .none }
    simp only [id_eq] at head
    cases h : q.compound with
    | some cmp =>
      rw [h] at head
      cases q
      cases h
      obtain ⟨a, block, ops, chosen⟩ := cmp.occurrence_complete ctx _ cells _ _ head runs
        (children (some cells))
      exact ⟨((block, ops), a, s), (select_cons_iff ..).mpr ⟨r, tail, rfl, chosen, rest⟩⟩
    | none =>
      rw [h] at head
      obtain ⟨a, block, chosen⟩ := Query.blockOccurrence_complete ctx db initial h seed _ _ head
        (fun a => cs.queries.zip (runs a)) cs.sample (by
          intro ranks allowed
          simpa only [runs, zip_run] using children (some cells) ranks allowed)
      refine ⟨((block, CompoundChoices.sample _), a, s), (select_cons_iff ..).mpr ?_⟩
      cases q
      cases h
      exact ⟨r, tail, rfl, chosen, rest⟩


end Belay.Sqlite.Model.Resolved
