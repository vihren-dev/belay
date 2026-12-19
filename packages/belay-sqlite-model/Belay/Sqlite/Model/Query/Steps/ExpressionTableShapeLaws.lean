module

public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionReadLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate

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

/-! Building a table for the next level of reads. -/

open Bags

/-- If each requested key has a suitable witness, a finite list of suitable witnesses
covers the keys without duplicates. Add a witness only when the tail lacks its key. -/
theorem witnesses_for_keys {α β : Type} [DecidableEq α] (keys : List α)
    (key : β → α) (P : β → Prop) (has : ∀ k ∈ keys, ∃ e, key e = k ∧ P e) :
    ∃ es : List β, (es.map key).Nodup ∧ (∀ e ∈ es, P e) ∧ ∀ k ∈ keys, k ∈ es.map key := by
  induction keys with
  | nil => exact ⟨[], by simp⟩
  | cons k ks ih =>
    obtain ⟨es, distinct, good, covered⟩ := ih fun i hi => has i (List.mem_cons_of_mem _ hi)
    by_cases hit : k ∈ es.map key
    · exact ⟨es, distinct, good, by simpa only [List.forall_mem_cons] using And.intro hit covered⟩
    · obtain ⟨e, he, ok⟩ := has k (by simp)
      refine ⟨e :: es, by simpa [he, hit] using distinct, by simpa [ok] using good, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [he]
      · exact List.mem_cons_of_mem _ (covered _ hi)

-- Keep the descriptor bounds proof in the theorem type across the module boundary.
set_option backward.proofsInPublic true in
/-- Suppose the old table is valid and all its entries lie below the given height.
Suppose the new entries have distinct keys, lie at that height and replay their inputs.
Adding the new entries gives a valid table and preserves every stack through that height.
The heights separate the keys. Equal lower stacks preserve validity. -/
theorem ExpressionRoot.extend_height {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t es : ExpressionTable p) (n : Nat)
    (f : Nat → List Value → SubqueryRun) (valid : t.Valid base db initial)
    (low : ∀ e ∈ t, p.expansion.bodies[e.body].height < n)
    (unique : (es.map ExpressionEntry.key).Nodup)
    (layer : ∀ e ∈ es, p.expansion.bodies[e.body].height = n ∧
      e.Replays (p.levels base db initial t n) db initial f) :
    (es ++ t : ExpressionTable p).Valid base db initial ∧
      ∀ d ≤ n, p.levels base db initial (es ++ t) d = p.levels base db initial t d := by
  have same (d : Nat) (hd : d ≤ n) := p.levels_eq_of_filter base db initial (es ++ t) t n d hd
  have drop : (es.filter fun e => (p.expansion.bodies[e.body]'e.body.isLt).height < n) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    rw [decide_eq_true_eq]
    exact Nat.not_lt_of_ge (Nat.le_of_eq (layer e mem).1.symm)
  have stacks (d : Nat) (hd : d ≤ n) :=
    same d hd (by rw [List.filter_append, drop, List.nil_append])
  refine ⟨⟨?_, ?_⟩, stacks⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨unique, valid.1, ?_⟩
    intro x hx y hy eq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    have bodies := p.body_eq (List.getElem_mem e.body.isLt) (List.getElem_mem a.body.isLt)
      (congrArg Prod.fst eq)
    have heights := congrArg ExpressionBody.height bodies
    exact (Nat.ne_of_lt (low a ha)) (heights.symm.trans (layer e he).1)
  · intro e he
    dsimp only [ExpressionEntry.Valid]
    rcases List.mem_append.mp he with he | he
    · obtain ⟨h, r⟩ := layer e he
      rw [h, stacks n (by omega)]
      exact ⟨r.1, r.2.1, r.2.2.1⟩
    · rw [stacks _ (Nat.le_of_lt (low e he))]
      exact valid.2 e he

/-! Tables that cover the required keys supply the same expression reads. -/

/-- If the prefix contains a key and all its entries replay their inputs, a successful
read at that key gives the selected input. Equal normalized cells have one answer.
Use the first matching entry of the prefix. -/
theorem ExpressionRoot.read_covered {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) (ls : List EvalContext) (es t : ExpressionTable p)
    (f : Nat → List Value → SubqueryRun) (b : ExpressionBody) (mem : b ∈ p.expansion.bodies)
    (row : List Value) (covered : (b.index, b.cells row) ∈ es.map ExpressionEntry.key)
    (replay : ∀ e ∈ es, e.Replays ls db initial f)
    (same : ∀ other, b.cells row = b.cells other → f b.index row = f b.index other)
    (safe : (p.read (es ++ t) db initial ls b.index row).fault = .none) :
    p.read (es ++ t) db initial ls b.index row = f b.index row := by
  let pred (e : ExpressionEntry p) := let a := (p.expansion.bodies[e.body]'e.body.isLt)
      a.index == b.index && e.cells == a.cells row
  obtain ⟨e, he, hk⟩ := List.mem_map.mp covered
  have bi := p.body_eq (List.getElem_mem e.body.isLt) mem (congrArg Prod.fst hk)
  change (p.expansion.bodies[e.body]'e.body.isLt) = b at bi
  have hc : e.cells = b.cells row := congrArg Prod.snd hk
  have exists_ : (es.find? pred).isSome := List.find?_isSome.mpr
    ⟨e, he, by simp only [pred, bi, hc, beq_self_eq_true, Bool.and_self]⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp exists_
  have hit : (es ++ t).find? pred = some a := by simp [List.find?_append, ha]
  have found := List.find?_some ha
  change (_ == _ && _ == _) = true at found
  obtain ⟨idx, cells⟩ := Bool.and_eq_true_iff.mp found
  have body := p.body_eq (List.getElem_mem a.body.isLt) mem (beq_iff_eq.mp idx)
  have cell : a.cells = b.cells row := (beq_iff_eq.mp cells).trans (congrArg (·.cells row) body)
  unfold read at safe ⊢
  rw [hit] at safe ⊢
  have matchInput := (replay a (List.mem_of_find?_eq_some ha)).2.2.2 safe
  change (p.expansion.bodies[a.body]'a.body.isLt) = b at body
  refine matchInput.trans ?_
  rw [body, cell]
  exact (same _ (b.cells_idem row).symm).symm

/-- At one row, two permitted reads agree when they agree at the current height and the
preceding contexts agree there. Coherence determines lower bodies, while both functions
return the same softened or empty input for tall or unknown indices. -/
theorem ExpressionRoot.agree_reads {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (n : Nat) (ls rs : List EvalContext)
    (f g : Nat → List Value → SubqueryRun) (row : List Value)
    (left : p.PermittedLevels base db initial (n+1)
      ({base with aggregates := [], subqueries := f} :: ls))
    (right : p.PermittedLevels base db initial (n+1)
      ({base with aggregates := [], subqueries := g} :: rs))
    (old : StackAgreesAt base ls rs row)
    (now : ∀ b ∈ p.expansion.bodies, b.height = n → f b.index row = g b.index row) :
    ∀ i, f i row = g i row := by
  obtain ⟨lower, f', lv, rd, coh, eq⟩ := left
  cases eq
  obtain ⟨lower', g', lv', rd', coh', eq'⟩ := right
  cases eq'
  intro i
  by_cases hit : ∃ b ∈ p.expansion.bodies, b.index = i
  · obtain ⟨b, hb, rfl⟩ := hit
    rcases Nat.lt_trichotomy b.height n with h | h | h
    · rw [coh b hb h row, coh' b hb h row]
      simpa only [List.headD_eq_head?_getD, List.head?_eq_getElem?] using (old 0).2.2.2.2 b.index
    · exact now b hb h
    · have a := (rd.2 b hb row).2
      have c := (rd'.2 b hb row).2
      simp only [ite_eq_left (show b.height ≥ ls.length by rw [permitted_length lv]; omega)] at a
      simp only [ite_eq_left (show b.height ≥ rs.length by rw [permitted_length lv']; omega)] at c
      exact a.trans c.symm
  · have miss : ∀ b ∈ p.expansion.bodies, b.index ≠ i := fun b hb eq => hit ⟨b, hb, eq⟩
    exact (rd.1 i miss row).trans (rd'.1 i miss row).symm

end Belay.Sqlite.Model.Resolved
