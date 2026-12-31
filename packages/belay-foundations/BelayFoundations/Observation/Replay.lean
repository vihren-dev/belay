import BelayFoundations.Observation.Dispatch
import BelayFoundations.Observation.Terminal

/-!
A fixed world gives one trace for each observation depth. A matching trace on
the right gives a forward simulation from that deterministic left run.
-/
set_option doc.verso true

namespace BelayFoundations.Obs
open Resumption Resumption.Schedule BelayFoundations.Exec
variable {I : Interface} {E A : Type} {R : Sem I}

/--
Read the trace of the deterministic run of a cut in the given world.
At depth zero the record is waiting. At positive depth, it records a
gap, returned value, or yield followed by a record of the residual.
Use the same world for each residual.
-/
def record (w : World I) : (n : Nat) → Cut I E A n → Trace E A
  | 0, _ => .waiting
  | n+1, p => match run w p with
    | .gap why => .gap why
    | .value (.inl a) => .done a
    | .value (.inr (e,t)) => .more e (record w n t)

/--
At every depth, the direct interpreter in the given world shows the
recorded trace for the cut. Unfold {name}`record` at positive depth and
recurse on the residual in the yield case.
-/
theorem recorded (w : World I) (n : Nat) (p : Cut I E A n) :
    Shows (direct w) n p (record w n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [record]
    rcases h : run w p with (a|⟨e,t⟩)|s
    · exact h
    · exact ⟨_,h,ih t⟩
    · exact h

/--
If the right cut shows the recorded trace of the left cut in the given
world and at the given depth, the left cut under {name}`direct` simulates
the right cut under its interpreter. The unique left outcome at positive
depth fixes the first match. In the yield case, recurse on the witnessed
right residual and the recorded left residual.
-/
theorem match_record (w : World I) (n : Nat) (p q : Cut I E A n)
    (h : Shows R n q (record w n p)) : Sim (direct w) R n p q := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro x hx
    change run w p = x at hx
    rw [record,hx] at h
    rcases x with (a|⟨e,t⟩)|s
    · exact ⟨_,h,.val (.done _)⟩
    · obtain ⟨u,ok,more⟩ := h
      exact ⟨_,ok,.val (.next e (ih t u more))⟩
    · exact ⟨_,h,.gap _⟩

/--
With a fixed world on the left, simulation at every depth is equivalent
to inclusion of every left timed trace among the right timed traces.
Use {name}`witness` to include traces from a simulation. In the converse,
transfer the recorded trace at each depth and use {name}`match_record`.
-/
theorem replay_iff (w : World I) (p q : Res I E A) :
    Strong (direct w) R p q ↔ ∀ t, timed (direct w) p t → timed R q t := by
  constructor
  · intro h t ht
    exact witness t.1 (h t.1) t.2 ht
  · intro h n
    exact match_record w n _ _ (h (n,_) (recorded w n _))

/--
In the same fixed world, assume timed-trace refinement for each pair of
participants. For the given shared scheduling program, their parallel
compositions satisfy timed-trace refinement. Use {name}`replay_iff`
to obtain the simulations of the participants and {name}`parallel_ok`
to combine them, with identical outcomes for the shared scheduler.
-/
theorem replay_parallel (w : World I) (f : Nat → Program I Bool)
    {p q a b : Res I E Unit} (pq : Ref (timed (direct w)) p q)
    (ab : Ref (timed (direct w)) a b) :
    Ref (timed (direct w)) (parallel f p a) (parallel f q b) := by
  apply (replay_iff _ _ _).mp
  apply parallel_ok _ ((replay_iff _ _ _).mpr pq) ((replay_iff _ _ _).mpr ab)
  intro i x h
  refine ⟨x,h,?_⟩
  cases x with
  | value a => exact .val rfl
  | gap s => exact .gap s

end BelayFoundations.Obs
