module

import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Steps.ExpressionBodySoundLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLinkLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionReadSoundLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! These laws identify which expression table entries a given context stack can read. -/

namespace Belay.Sqlite.Model.Resolved

-- Keep the descriptor bounds proof in the theorem type across the module boundary.
set_option backward.proofsInPublic true in
/-- For every table, stack, index and row, let the bound be at least the stack length.
Keeping entries with descriptor height below the bound preserves the read.
A removed entry and the default for its descriptor both lack a body result.
Entries for the same index have the same descriptor by {name}`ExpressionRoot.body_eq`. -/
theorem ExpressionRoot.read_filter_height {q : Query} (p : ExpressionRoot q)
    (db : Database) (initial : Option Database) (ls : List EvalContext)
    (t : ExpressionTable p) (n i : Nat) (row : List Value) (bound : ls.length ≤ n) :
    p.read (t.filter fun e => p.expansion.bodies[e.body].height < n) db initial ls i row =
      p.read t db initial ls i row := by
  let fits := fun (e : ExpressionEntry p) => decide ((p.expansion.bodies[e.body]'e.body.isLt).height < n)
  let key := fun (e : ExpressionEntry p) =>
    let b := (p.expansion.bodies[e.body]'e.body.isLt)
    b.index == i && e.cells == b.cells row
  have sameHeight {e d : ExpressionEntry p} (a : key e) (b : key d) :
      (p.expansion.bodies[e.body]'e.body.isLt) = (p.expansion.bodies[d.body]'d.body.isLt) := by
    refine p.body_eq (a := (p.expansion.bodies[e.body]'e.body.isLt)) (b := (p.expansion.bodies[d.body]'d.body.isLt))
      (List.getElem_mem e.body.isLt) (List.getElem_mem d.body.isLt) ?_
    simp only [key, Bool.and_eq_true, beq_iff_eq] at a b
    exact a.1.trans b.1.symm
  by_cases allFit : ∀ e ∈ t, key e → fits e = true
  · have eq : (t.filter fits).find? key = t.find? key := by
      induction t with
      | nil => rfl
      | cons e t ih =>
        have later := ih fun d hd => allFit d (List.mem_cons_of_mem _ hd)
        cases h : key e <;> cases hf : fits e <;>
          simp_all
    unfold read
    rw [eq]
  · simp only [Classical.not_forall] at allFit
    obtain ⟨d, _, hd, tall⟩ := allFit
    have short (e : ExpressionEntry p) (h : key e) :
        ¬ (p.expansion.bodies[e.body]'e.body.isLt).height + 1 ≤ ls.length := by
      rw [sameHeight h hd]
      simp only [fits, decide_eq_true_eq] at tall
      omega
    have miss : (t.filter fits).find? key = none := by
      apply List.find?_eq_none.mpr
      intro e he h
      have hf := (List.mem_filter.mp he).2
      unfold fits at hf tall
      rw [sameHeight h hd] at hf
      exact tall hf
    have shortBody {b : ExpressionBody} (mem : b ∈ p.expansion.bodies) (idx : b.index = i) :
        ¬ b.height + 1 ≤ ls.length := by
      have index := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hd).1
      have eq := p.body_eq (b := (p.expansion.bodies[d.body]'d.body.isLt)) mem (List.getElem_mem ..)
        (idx.trans index.symm)
      rw [eq]
      exact short d hd
    unfold read
    rw [miss]
    cases hit : t.find? key with
    | none => rfl
    | some e =>
      have h := List.find?_some hit
      have lookup : (p.expansion.bodies.find? (·.index == i)).isSome :=
        List.find?_isSome.mpr ⟨_, List.getElem_mem e.body.isLt,
          (Bool.and_eq_true_iff.mp h).1⟩
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp lookup
      have bad := shortBody (List.mem_of_find?_eq_some hb) (by simpa using List.find?_some hb)
      have unavailable := short e h
      rw [Fin.getElem_fin] at unavailable
      simp [hb, ExpressionBody.run, unavailable, bad, guard, failure, bind,
        Option.bind, expressionInput]

-- Keep the descriptor bounds proof in the theorem type across the module boundary.
set_option backward.proofsInPublic true in
/-- Two tables with the same entries below a height give the same stack through that
height. At each successor, {name}`ExpressionRoot.read_filter_height` discards every entry
too tall for the lower stack. The zero stack uses only the statement bindings. -/
theorem ExpressionRoot.levels_eq_of_filter {q : Query} (p : ExpressionRoot q)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (t u : ExpressionTable p) (n depth : Nat) (fits : depth ≤ n)
    (same : t.filter (fun e => p.expansion.bodies[e.body].height < n) =
      u.filter (fun e => p.expansion.bodies[e.body].height < n)) :
    p.levels base db initial t depth = p.levels base db initial u depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    have lower := ih (by omega) same
    simp only [levels, lower, List.cons.injEq, and_true]
    congr 1
    funext i row
    let ls := p.levels base db initial u depth
    have bound : ls.length ≤ n := by simpa only [ls, p.levels_length] using fits
    exact (p.read_filter_height db initial ls t n i row bound).symm.trans
      (same ▸ p.read_filter_height db initial ls u n i row bound)
end Belay.Sqlite.Model.Resolved
