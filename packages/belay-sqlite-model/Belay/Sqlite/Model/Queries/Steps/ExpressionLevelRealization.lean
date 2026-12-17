import Belay.Sqlite.Model.Query.Steps.ExpressionRootSoundLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
import Belay.Sqlite.Model.Query.Steps.FiniteDemandLaws
import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import Belay.Sqlite.Model.Queries.Steps.ExpressionLayerAgreement

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- For any finite list of rows, a valid finite table reproduces a permitted stack on
those rows. Its entries lie strictly below the stack depth. Assume reads in valid
tables succeed. At each height collect the lower demands, realize them first, and add
one replay entry for each requested normalized key. -/
theorem ExpressionRoot.realize_levels {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database)
    (safe : ∀ t : ExpressionTable p, t.Valid base db initial → p.ReadsSucceed base db initial t)
    (n : Nat) (ls : List EvalContext) (allowed : p.PermittedLevels base db initial n ls)
    (rows : List (List Value)) :
    ∃ t : ExpressionTable p, t.Valid base db initial ∧
      (∀ e ∈ t, p.expansion.bodies[e.body].height < n) ∧
      ∀ row ∈ rows, StackAgreesAt base ls (p.levels base db initial t n) row := by
  induction n generalizing ls rows with
  | zero =>
    refine ⟨[], ExpressionTable.valid_nil .., by simp, ?_⟩
    rw [show ls = [_] from allowed]
    exact fun row _ j => EvalContext.agreesAt_self _ row
  | succ n ih =>
    obtain ⟨lower, f, permitted, reads, coherent, rfl⟩ := allowed
    let indices := (List.finRange p.expansion.bodies.length).filter fun j =>
      p.expansion.bodies[j].height == n
    let jobs := indices.flatMap fun j => rows.map fun row => (j, row)
    let key := fun (job : Fin p.expansion.bodies.length × List Value) =>
      let b := p.expansion.bodies[job.1]
      (b.index, b.cells job.2)
    let suitable (t : ExpressionTable p) (e : ExpressionEntry p) :=
      p.expansion.bodies[e.body].height = n ∧ e.Replays (p.levels base db initial t n) db initial f
    have demands := FiniteDemand.all (agree := fun row t =>
      StackAgreesAt base lower (p.levels base db initial t n) row) jobs
      (P := fun job t => ∃ e, e.key = key job ∧ suitable t e) (by
        intro job hj
        obtain ⟨j, mem, chosen⟩ := List.mem_flatMap.mp hj
        obtain ⟨row, _, rfl⟩ := List.mem_map.mp chosen
        have hn := beq_iff_eq.mp (List.mem_filter.mp mem).2
        apply (p.demand_entry base db initial n lower (permitted_length permitted) f reads
          j hn row).imp
        intro t h
        obtain ⟨e, ej, cells, ok⟩ := h
        have heights := congrArg (fun k : Fin p.expansion.bodies.length =>
          p.expansion.bodies[k].height) ej
        exact ⟨e, by simp only [ExpressionEntry.key, key, ej, cells], heights.trans hn, ok⟩)
    obtain ⟨extra, entries⟩ := demands
    obtain ⟨t, valid, low, old⟩ := ih lower permitted (rows ++ extra)
    have supply := entries t fun row hr => old row (List.mem_append_right _ hr)
    obtain ⟨es, distinct, layer, cover⟩ := witnesses_for_keys (jobs.map key) ExpressionEntry.key
      (suitable t) (by
        intro k hk
        obtain ⟨job, hj, rfl⟩ := List.mem_map.mp hk
        exact supply job hj)
    let u : ExpressionTable p := es ++ t
    obtain ⟨vu, stacks⟩ := p.extend_height base db initial t es n f valid low distinct layer
    have stack := stacks n (Nat.le_refl _)
    refine ⟨u, vu, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_le (Nat.le_of_eq (layer e he).1)
      · exact Nat.lt_succ_of_lt (low e he)
    · intro row member
      have agrees := old row (List.mem_append_left _ member)
      rw [← stack] at agrees
      intro pos
      cases pos with
      | succ j => exact agrees j
      | zero =>
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        apply p.agree_reads base db initial n lower (p.levels base db initial u n) f
          (p.read u db initial (p.levels base db initial u n)) row
          ⟨lower, f, permitted, reads, coherent, rfl⟩
          (p.permitted_levels base db initial u (n+1) vu (safe u vu)) agrees
        intro b mem height
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
        let i : Fin p.expansion.bodies.length := ⟨j, hj⟩
        have job : (i, row) ∈ jobs := List.mem_flatMap.mpr ⟨i,
          List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr height⟩,
          List.mem_map.mpr ⟨row, member, rfl⟩⟩
        apply Eq.symm
        apply p.read_covered db initial _ es t f _ (List.getElem_mem hj) row
          (cover _ (List.mem_map.mpr ⟨(i,row),job,rfl⟩))
          (fun e he => stack.symm ▸ (layer e he).2) (reads.2 _ (List.getElem_mem hj) row).1
        exact height ▸ safe u vu _ (List.getElem_mem hj) row

end Belay.Sqlite.Model.Resolved
