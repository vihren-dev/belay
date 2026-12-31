import BelayFoundations.Observation.Composition

/-!
The scheduler runs one active participant per dispatch. The simulation
keeps the active residual and shortens the idle participant's cut.
-/
set_option doc.verso true

namespace BelayFoundations.Obs
open Resumption Resumption.Schedule BelayFoundations.Exec
variable {I : Interface} {E : Type} {L R : Sem I}

/--
Two retired tasks are related. Two active tasks are related if their cuts
simulate at the given depth. A retired task cannot match an active task.
-/
inductive Related (L R : Sem I) (n : Nat) : Task I E n → Task I E n → Prop
  /-- Both tasks have retired. -/
  | none : Related L R n none none
  /-- Both tasks are active, with simulated residual cuts. -/
  | some {p q} : Sim L R n p q → Related L R n (some p) (some q)

/--
Assume the initial cuts simulate at the successor depth and the two
dispatch continuations give simulated cuts for every related pair of
tasks at the smaller depth. Then the two dispatches simulate at the
successor depth. Use the sequencing law and translate a return to a
silent yield with a retired task. Translate a yield to a matching event
with related active tasks. Gaps propagate through sequencing.
-/
theorem dispatch_ok (n : Nat) {a b : Cut I E Unit (n+1)}
    {f g : Task I E n → Cut I E Unit n}
    (h : Sim L R (n+1) a b)
    (k : ∀ t u, Related L R n t u → Sim L R n (f t) (g u)) :
    Sim L R (n+1) (act a f) (act b g) := by
  rw [act,act,Sim]
  apply follow h
  intro x y m
  cases m with
  | done a => cases a; exact returns (.next none (k _ _ .none))
  | next e sub => exact returns (.next e (k _ _ (.some sub)))

/--
If the scheduler programs match at every choice index, including matching
gap reasons, and the two task pairs are related at the given depth, then
the mixed cuts simulate at that depth and the given index. Induct on
depth and inspect which tasks are active. With two active tasks, match
the selection, dispatch the chosen task, and shorten the other task.
-/
theorem mix_ok {f g : Nat → Program I Bool} (sched : ∀ i, Supports L R Eq (f i) (g i))
    (n i : Nat) {a b c d : Task I E n}
    (left : Related L R n a b) (right : Related L R n c d) :
    Sim L R n (mix f n i a c) (mix g n i b d) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    cases left with
    | none =>
      cases right with
      | none => exact returns (.done ())
      | some h => exact dispatch_ok n h (fun _ _ h' => ih _ .none h')
    | some l =>
      cases right with
      | none => exact dispatch_ok n l (fun _ _ l' => ih _ l' .none)
      | some r =>
        rw [mix,mix,Sim]
        apply follow (sched i)
        rintro pick _ rfl
        cases pick with
        | false =>
          exact dispatch_ok n r (fun _ _ r' => ih _ (.some (shorter n l)) r')
        | true =>
          exact dispatch_ok n l (fun _ _ l' => ih _ l' (.some (shorter n r)))

/--
If the scheduling programs match at every choice index and each pair of
participants simulates at every depth, the two scheduled parallel
compositions simulate at every depth. Apply {name}`mix_ok` with both
participants active at index zero.
-/
theorem parallel_ok {p q a b : Res I E Unit} {f g : Nat → Program I Bool}
    (sched : ∀ i, Supports L R Eq (f i) (g i))
    (left : Strong L R p q) (right : Strong L R a b) :
    Strong L R (parallel f p a) (parallel g q b) :=
  fun n => mix_ok sched n 0 (.some (left n)) (.some (right n))

end BelayFoundations.Obs
