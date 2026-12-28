import BelayFoundations.Laws.Loop
import BelayFoundations.Laws.Local

set_option doc.verso true

/-! Opt into tactics for application proofs. They reduce traversals and loops
to local obligations and leave remaining goals available for manual proofs. -/

namespace BelayFoundations.Application
open Exec

/-- If every step succeeds and preserves a chosen measure in a world, every
list traversal in that world succeeds, produces one answer per input and
preserves the measure. For example, take the total across stock compartments.
Use {name}`mapM_trace` for more general contracts. The proof transports equality
along the trace and reads its length. -/
theorem traversal {I : Interface} {S E X Y M : Type}
    {w : World I} {f : X → App I S E Y} {xs : List X} {s : S} {n : Nat}
    (measure : S → M)
    (step : ∀ x a i, ∃ y b j, observe w (f x) a i = .success y b j ∧
      measure b = measure a) :
    ∃ ys u k, observe w (xs.mapM f) s n = .success ys u k ∧
      ys.length = xs.length ∧ measure u = measure s := by
  obtain ⟨ys,u,k,eq,tr⟩ := mapM_trace
    (R := fun _ a _ _ b _ => measure b = measure a) step xs s n
  exact ⟨ys,u,k,eq,tr.length,tr.preserves (fun b _ => measure b = measure s)
    (fun _ _ _ _ _ _ h e => h.trans e) rfl⟩

/-- Reduce a traversal to a step with caller-chosen request, state and supply
binders. Use {name}`traversal` directly for a previously proved step. -/
scoped macro "verifyTraversal " m:term " with " x:ident a:ident i:ident : tactic =>
  `(tactic| (refine traversal $m ?step; intro $x $a $i))

/-- Simplify public equations with explicitly supplied definitions and facts.
For a successful step, recover the three witnesses from the reply equality.
Leave nontrivial obligations as ordinary Lean goals. -/
scoped macro "checkSteps " "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (try simp [$ds,*]
             all_goals try refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
             all_goals try dsimp only
             all_goals first | rfl | omega | skip))

/-- Move a concrete run into the observation vocabulary when possible, then
simplify. Supply the handler definition and any relevant local facts. -/
scoped macro "verify " "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (try apply Laws.by_observation
             checkSteps [$ds,*]))

/-- Reduce one list loop to initial, exhausted and step obligations. A caller
label prefixes each role so nested loops can be addressed independently.
Supply a predicate on the remaining list and an explicit reply postcondition.
Use {name}`forIn_rule` directly to reuse a manual loop proof. -/
scoped macro "verify " label:ident " maintaining " inv:term " ensuring " post:term : tactic => do
  let initial := Lean.mkIdent (label.getId ++ `initial)
  let exhausted := Lean.mkIdent (label.getId ++ `exhausted)
  let step := Lean.mkIdent (label.getId ++ `step)
  `(tactic| refine forIn_rule (post := $post) $inv ?$initial ?$exhausted ?$step)

/-- Print the remaining labeled obligations and their local hypotheses.
No goal is solved or changed, so manual reasoning can continue immediately. -/
scoped macro "explainGoals" : tactic =>
  `(tactic| all_goals trace_state)

end BelayFoundations.Application
