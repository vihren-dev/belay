import BelayFoundations.Observation.Linear

set_option doc.verso true

/-! Connect the terminal tests on cuts with complete cursor executions.
The frames remember every yield, even when the worker state never changes. -/

namespace BelayFoundations.Obs
open Exec Resumption Completion
variable {I J : Interface} {E A S : Type}

/-- Turn a cursor into a step on labelled checkpoints. Start with an absent
event. Each subsequent pending frame carries the event of the preceding yield.
The client receives only its own state when resuming. -/
def labelled (p : Move I E S A) : Slice.Step I (Option E × S) A :=
  fun x => p x.2

/-- At every budget, a trace of a cursor ends in a given result or gap exactly
when the corresponding slice admits that terminal frame. The previous event
does not affect the cursor. Peel off the first segment. A gap or return fixes
the terminal frame, and a yield reduces the budget on each side by one. -/
theorem trace_slice (L : Sem I) (p : Move I E S A) (n : Nat) (s : S)
    (last : Option E) (o : End A) :
    (∃ t, Shows L n (Resumption.observe p n s) t ∧ (visible t).2 = some o) ↔
      L.ok (Slice.take (labelled p) n (last,s)) (stop o) := by
  induction n generalizing s last with
  | zero => cases o <;> simp [Shows, visible, Slice.take, L.ret, stop]
  | succ n ih =>
    rw [Resumption.observe, Slice.take, L.bind]
    constructor
    · rintro ⟨t, h, terminal⟩
      obtain ⟨z,hz,rest⟩ := peel.mp h
      obtain ⟨x,hx,eq⟩ := (L.bind _ _ _).mp hz
      refine ⟨x,hx,?_⟩
      rcases x with (a|⟨event,next⟩)|why
      · obtain rfl := (L.ret _ _).mp eq
        cases rest
        simp [visible] at terminal
        subst o
        exact (L.ret _ _).mpr rfl
      · obtain rfl := (L.ret _ _).mp eq
        cases rest with
        | more _ tail => exact (ih next event).mp ⟨_,tail,terminal⟩
      · change End.gap why = z at eq
        subst z
        cases rest
        simp [visible] at terminal
        subst o
        rfl
    · rintro ⟨x,hx,tail⟩
      rcases x with (a|⟨event,next⟩)|why
      · have eq : End.value (.inl a) = stop (S := Option E × S) o := (L.ret _ _).mp tail
        cases o <;> simp [stop] at eq
        subst a
        exact ⟨.done _, (L.bind _ _ _).mpr ⟨_,hx,(L.ret _ _).mpr rfl⟩, rfl⟩
      · obtain ⟨t,ht,terminal⟩ := (ih next event).mpr tail
        exact ⟨.more event t, ⟨_,(L.bind _ _ _).mpr ⟨_,hx,(L.ret _ _).mpr rfl⟩,ht⟩, terminal⟩
      · change End.gap why = stop (S := Option E × S) o at tail
        cases o <;> simp [stop] at tail
        subst why
        exact ⟨.gap _, (L.bind _ _ _).mpr ⟨_,hx,rfl⟩, rfl⟩

/-- A terminal observation of the unfolded cursor is possible exactly when
some complete labelled execution reaches it. The global assumption must
accept every local path reaching that end. Combine {name}`trace_slice` with
{name}`Completion.project`, keeping the witnessing budget. -/
theorem ends_iff (r : (q : I.Q) → Spec J (I.A q)) (u : World J)
    (p : Move I E S A) (s : S) (o : End A)
    (allow : (Nat → Frame A (Option E × S)) → Prop)
    (accept : ∀ t, Path (edge r (labelled p) u) (.value (.inr (none,s))) t →
      ∀ n, t n = stop o → allow t) :
    ends (contract r u) (Resumption.unfold p s) o ↔
    Outcome (Admitted (edge r (labelled p) u) (.value (.inr (none,s))) allow) o := by
  rw [Completion.project r u _ _ _ _ accept]
  constructor
  · rintro ⟨⟨n,t⟩,h,e⟩
    exact ⟨n, (trace_slice (contract r u) p n s none o).mp ⟨t,h,e⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨t,ht,e⟩ := (trace_slice (contract r u) p n s none o).mpr h
    exact ⟨(n,t),ht,e⟩

end BelayFoundations.Obs
