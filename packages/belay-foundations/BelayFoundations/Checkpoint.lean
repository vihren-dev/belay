import BelayFoundations.Stateful
import BelayFoundations.Resumption

set_option doc.verso true

/-! Keep the state of an operation handler in the runnable checkpoint. A choice
supply or a commitment made before a pause then survives the next pull. -/

namespace BelayFoundations.Resumption
open Exec
variable {O I : Interface} {E S T A : Type}

/-- Move handler state into either the final answer or the next checkpoint.
Use this when interpreting a cursor that makes stateful requests. -/
def thread (f : (q : O.Q) → StateT T (Program I) (O.A q)) (p : Move O E S A) :
    Move I E (S × T) (A × T) := fun (s,t) => do
  let (out,next) ← interpret (stateImpl f) (p s) t
  match out with
  | .inl a => pure (.inl (a,next))
  | .inr (e,s') => pure (.inr (e,s',next))

/-- Put the handler state in the result or checkpoint after driving a cursor.
This changes only the nesting of pairs and sums. -/
def attach : (List E × (A ⊕ S)) × T → List E × ((A × T) ⊕ (S × T))
  | ((xs,.inl a),t) => (xs,.inl (a,t))
  | ((xs,.inr s),t) => (xs,.inr (s,t))

/-- For every budget, cursor and starting states, threading the handler per
segment gives the same tree as interpreting the whole finite drive, including
the final handler state. Induct on the budget. Distribute interpretation over
bind and use the smaller budget at the actual successor states. -/
theorem thread_drive (f : (q : O.Q) → StateT T (Program I) (O.A q))
    (p : Move O E S A) (n : Nat) (s : S) (t : T) :
    drive (thread f p) n (s,t) =
      (interpret (stateImpl f) (drive p n s) t).bind fun out => .ret (attach out) := by
  have seq {X Y : Type} (a : Program O X) (k : X → Program O Y) (u : T) :
      interpret (stateImpl f) (a.bind k) u =
        (interpret (stateImpl f) a u).bind fun x => interpret (stateImpl f) (k x.1) x.2 := by
    rw [interpret_bind (stateImpl f) (by intros; rfl)]
    rfl
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [drive, drive, seq]
    unfold thread
    simp only [Bind.bind, Program.bind_assoc]
    congr 1
    funext x
    rcases x with ⟨a|⟨e,u⟩,v⟩
    · rfl
    · change (drive (thread f p) n (u,v)).bind _ = _
      rw [ih, seq, Program.bind_assoc, Program.bind_assoc]
      congr 1
      funext y
      rcases y with ⟨⟨xs,_|_⟩,_⟩ <;> rfl

end BelayFoundations.Resumption
