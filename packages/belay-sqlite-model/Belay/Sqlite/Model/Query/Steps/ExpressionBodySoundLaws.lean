module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! A valid pick for an expression body gives a permitted input to its reader. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- In a forest with one root, a valid ranked result belongs to a root meaning at the supplied
stack and outer row. Apply {name}`Occurrences.sound` and extract the head of the singleton. -/
theorem Occurrences.permits_head {q cs} (ctx : EvalContext) (db : Database)
    (initial : Option Database)
    (c : (Occurrences.cons q cs .nil).Cert) (outer : Option (List Value))
    (below : Option (List EvalContext)) {r : NestedResult}
    (ran : ((Occurrences.cons q cs .nil).run ctx db initial c outer below).head?.join = some r)
    (valid : r.valid = true) (ranking : r.hasRanking = true) :
    ∃ m ∈ (Occurrences.cons q cs .nil).meanings ctx db initial outer below, m r.ranked := by
  let t := Occurrences.cons q cs .nil
  have one : t.run ctx db initial c outer below = [some r] := by
    simpa only [t, Occurrences.run, List.head?_cons, Option.join_some, List.cons.injEq,
      and_true] using ran
  have good : (t.run ctx db initial c outer below).all resultReady = true := by
    simp [one, resultReady, valid, ranking]
  have ok := t.sound ctx db initial c outer good
  rw [one] at ok
  obtain ⟨_, _, eqs, perm, _⟩ := (select_cons_iff ..).mp ok
  have h := (List.cons.inj eqs).1
  change r.ranked = _ at h
  exact ⟨_, List.mem_cons_self .., h.symm ▸ perm⟩

/-- Every valid ranked result of a body at any stack is permitted on its supplied cells.
A successful run has enough levels. Apply {name}`Occurrences.permits_head` at its context. -/
theorem ExpressionBody.permits_run (b : ExpressionBody) (lower : List EvalContext) (db : Database)
    (initial : Option Database) (cells : Option (List Value)) (c : b.tree.Cert) {r : NestedResult}
    (ran : b.run lower db initial cells c = some r) (valid : r.valid = true)
    (ranked : r.hasRanking = true) : b.meaning lower db initial cells r.ranked := by
  unfold ExpressionBody.run at ran
  by_cases enough : b.height + 1 ≤ lower.length
  · simp only [enough, guard, ↓reduceIte, bind, Option.bind, pure, Pure.pure] at ran
    unfold ExpressionBody.meaning
    split at ran
    · rename_i ctx rest h
      rw [h]
      exact ⟨enough, Occurrences.permits_head ctx db initial c _ _ ran valid ranked⟩
    · contradiction
  · simp [enough, guard, failure, bind, Option.bind] at ran

/-- For every reader and result, a valid pick puts the rows in an arrangement of its ranking.
Use the first-group law for a scalar. Other readers keep the group order. -/
theorem ExpressionReader.arranges_pick : (k : ExpressionReader) → (pick : k.Pick) →
    (r : NestedResult) → k.ValidPick pick (some r) →
      r.ranked.arrange (selectFirst r.groups.flatten (k.first? pick))
  | .scalar, _, _, h => scalarPickValid_arrange h
  | .membership, _, _, _ | .existence, _, _, _ => Ranked.arrange_map_ofList _

/-- For every stack and prefix, any available sample result of the body has valid choices.
An unavailable sample requires nothing. Use the forest sample law at the selected depth. -/
theorem ExpressionBody.valid_sample (b : ExpressionBody) (ls : List EvalContext) (db : Database)
    (initial : Option Database) (cells : Option (List Value)) :
    (b.run ls db initial cells b.tree.sample).all (·.valid) = true := by
  unfold ExpressionBody.run
  by_cases enough : b.height + 1 ≤ ls.length
  · simp only [enough, guard, ↓reduceIte, bind, Option.bind, pure, Pure.pure]
    split
    · rename_i ctx rest _
      have h := b.tree.valid_sample ctx db initial (some (cells.getD [])) (some rest)
      simpa only [Occurrences.valid, ExpressionBody.tree, Occurrences.run, List.all_cons,
        List.all_nil, Bool.and_true, List.head?_cons, Option.join_some] using h
    · rfl
  · simp [enough, guard, failure, bind, Option.bind]

/-- For each body, stack, certificate and pick, assume every available answer is valid and
its selected rows arrange its ranking. Assume the read has no fault when the stack fits.
A short stack gives the missing input. Otherwise the supplied rows arrange a permitted
ranking and the input succeeds without a fault. Extract the ending and ranking from the fault. -/
theorem ExpressionBody.permits_input (b : ExpressionBody) (lower : List EvalContext) (db : Database)
    (initial : Option Database) (cells : Option (List Value)) (c : b.tree.Cert)
    (pick : Option (List Value)) (answer : Option NestedResult)
    (ran : b.run lower db initial cells c = answer)
    (ok : answer.all (·.valid) = true)
    (arranged : ∀ r, answer = some r →
      r.ranked.arrange (selectFirst r.groups.flatten pick))
    (safe : b.height < lower.length → (expressionInput answer pick).fault = .none) :
    if b.height ≥ lower.length then expressionInput answer pick = expressionInput none none
    else ∃ rank rows, b.meaning lower db initial cells rank ∧ rank.arrange rows ∧
      expressionInput answer pick = { rows, fault := .none, ending := .done } := by
  split
  · have short : ¬b.height + 1 ≤ lower.length := by omega
    have missing : answer = none := by
      rw [← ran]
      simp [ExpressionBody.run, short, guard, failure, bind, Option.bind]
    rw [missing]
    rfl
  · specialize safe (by omega)
    cases answer with
    | none => contradiction
    | some r =>
      have success : r.hasRanking = true ∧ r.ending = .done := by
        simpa [expressionInput, Bool.and_eq_true] using safe
      refine ⟨_, _, ExpressionBody.permits_run b lower db initial cells c ran ok success.1,
        arranged r rfl, ?_⟩
      simp [expressionInput, success.1, success.2]

end Belay.Sqlite.Model.Resolved
