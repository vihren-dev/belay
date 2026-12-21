module

import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.FiniteDemandLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.OccurrenceArrangementsLaws
import all Belay.Sqlite.Model.Query.Steps.OccurrenceMeaningDemandLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! Agreement on a finite set of reads for a stack of contexts. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- At every position in the two stacks, the contexts agree on this row. An index past
the end uses the supplied context. Use the same fallback on both sides. -/
def StackAgreesAt (base : EvalContext) (ls rs : List EvalContext) (row : List Value) : Prop :=
  ∀ j : Nat, (ls[j]?.getD base).AgreesAt (rs[j]?.getD base) row

/-- A context agrees with itself on every row and index. All five observations coincide. -/
theorem EvalContext.agreesAt_self (a : EvalContext) (row : List Value) : a.AgreesAt a row :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- At equal lengths, looking up every list position in order recovers the list.
Compare its length and each member with the original. -/
private theorem context_list (base : EvalContext) (xs : List EvalContext) (n : Nat)
    (len : n = xs.length) : (List.range n).map (fun i => xs[i]?.getD base) = xs := by
  subst n
  apply List.ext_getElem <;> simp_all

/-- Suppose a singleton meaning at the updated stack head permits a ranking with the
stack tail below it. Suppose the update preserves agreement on each row. There are finitely
many rows such that every stack of the same length that agrees on those rows still permits
the ranking at its updated head with its tail. Compare positions in the two stacks and apply
{name}`Occurrences.demand_meanings`. -/
theorem Occurrences.demand_head {q cs} (base : EvalContext) (db : Database)
    (initial : Option Database) (outer : Option (List Value)) (ls : List EvalContext)
    (update : EvalContext → EvalContext)
    (preserves : ∀ a b row, a.AgreesAt b row → (update a).AgreesAt (update b) row)
    {rank : Ranked (List Value)}
    (allowed : ∃ m ∈ (Occurrences.cons q cs .nil).meanings (update (ls.headD base))
      db initial outer (some ls.tail), m rank) :
    ∃ keys : List (List Value), ∀ rs : List EvalContext, rs.length = ls.length →
      (∀ row ∈ keys, StackAgreesAt base ls rs row) →
      ∃ m ∈ (Occurrences.cons q cs .nil).meanings (update (rs.headD base))
        db initial outer (some rs.tail), m rank := by
  let ctx (rs : List EvalContext) : Option Nat → EvalContext
    | none => update (rs.headD base)
    | some j => rs.tail[j]?.getD base
  let idx := (List.range ls.tail.length).map some
  have recover (rs : List EvalContext) (eq : rs.length = ls.length) :
      idx.map (ctx rs) = rs.tail := by
    simpa only [idx, List.map_map, Function.comp_def, ctx] using
      context_list base rs.tail ls.tail.length (by simp [eq])
  let R := StackAgreesAt base ls
  let demand := fun row rs => R rs row
  have keep (s : Option Nat) (row : List Value) :
      FiniteDemand demand fun rs => (ctx ls s).AgreesAt (ctx rs s) row := by
    apply (FiniteDemand.key (agree := demand) row).imp
    intro rs h
    cases s with
    | none => exact preserves _ _ _ (by simpa [List.headD_eq_head?_getD, List.head?_eq_getElem?]
                                       using h 0)
    | some j => simpa [ctx, List.getElem?_tail] using h (j+1)
  let t := Occurrences.cons q cs .nil
  have sel : ((t.meanings (ctx ls none) db initial outer
      ((some idx).map (·.map (ctx ls)))).mapM id : ND _) [rank] := by
    rw [Option.map_some, recover ls rfl]
    obtain ⟨m, hm, ok⟩ := allowed
    simp only [meanings, List.mem_singleton] at hm
    subst m
    exact (select_cons_iff ..).mpr ⟨_, [], rfl, ok, rfl⟩
  obtain ⟨keys, works⟩ := t.demand_meanings (ctx ls) ctx keep db initial none outer (some idx) sel
  refine ⟨keys, fun rs len same => ?_⟩
  have picked := works rs same
  simp only [Option.map_some, recover rs len] at picked
  obtain ⟨_, _, eq, allowed, _⟩ := (select_cons_iff ..).mp picked
  cases eq
  exact ⟨_, List.mem_cons_self .., allowed⟩

/-- A permitted stack has one context for each positive depth and one at zero.
Induct on depth and count the new head. -/
theorem ExpressionRoot.permitted_length {q : Query} {p : ExpressionRoot q} {base : EvalContext}
    {db : Database} {initial : Option Database} {n : Nat} {ls : List EvalContext}
    (h : p.PermittedLevels base db initial n ls) : ls.length = n + 1 := by
  induction n generalizing ls with
  | zero => rw [show ls = [_] from h]; rfl
  | succ n ih =>
    obtain ⟨lower, _, good, _, _, rfl⟩ := h
    simp [ih good]

end Belay.Sqlite.Model.Resolved
