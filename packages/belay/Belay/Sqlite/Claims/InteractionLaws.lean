import Belay.Sqlite.Program.Interaction
import Belay.Sqlite.Claims.ReplyChecks

set_option doc.verso true

/-! The execution theory reduces total and liberal obligations for one host
request to checks on the replies of each statement execution. -/

namespace Belay.Sqlite.Interaction
open Belay.Sqlite.Model Belay.Core

/-- For any context, divergence policy, request, continuation, postcondition
and starting state, an ended step fails the precondition. A continuing step
requires {name}`Reply.Checked` for every execution, with the original request
and concrete response prefixed and the execution's successor passed to the
continuation. Proof sketch: unfold {name}`Program.pre`, eliminate the chosen
execution record and apply {name}`Reply.checked_iff` using the sample witness
from {name}`Reply.continued_sample`. -/
theorem pre_issue {A : Type} (ctx : ResolveContext) (allow : Bool)
    (q : Request) (k : Reply → Program Command A)
    (post : A → List Event → State → Prop) (s : State) :
    Program.pre (specification ctx) allow (.ask (.issue q) k) post s ↔
      match runScriptStep ctx s.clock s.index s.connection q.statement q.values with
      | .ended _ => False
      | .continued output next others =>
        ∀ found ∈ (RunStep.continued output next others).executions,
          Reply.Checked (runScriptPermits ctx s.clock s.index s.connection q.statement q.values)
            (fun reply => Program.pre (specification ctx) allow (k reply)
              (fun a es => post a (.request q :: .response reply :: es)) (s.advance found.next))
            found.output := by
  rw [Program.pre]
  change (∀ r, Admits ctx s q r → _) ↔ _
  unfold Admits
  cases h : runScriptStep ctx s.clock s.index s.connection q.statement q.values with
  | ended =>
    constructor
    · exact fun all => all (stopped q) (.inl rfl)
    · exact False.elim
  | continued output next others =>
    constructor
    · intro all found member
      apply (Reply.checked_iff _ _ _ (Reply.continued_sample h found member)).mpr
      intro reply legal
      exact all (returned q reply (s.advance found.next)) ⟨found, member, reply, legal, rfl⟩
    · rintro all r ⟨found, member, reply, legal, rfl⟩
      exact (Reply.checked_iff _ _ _ (Reply.continued_sample h found member)).mp
        (all found member) reply legal

end Belay.Sqlite.Interaction
