import BelayFoundations.Resumption.Consumption

set_option doc.verso true

/-! Use guarded recursion to describe cursor loops. A loop with silent
yields also has a finite slice interpretation. -/
namespace BelayFoundations.Resumption
open BelayFoundations.Exec
variable {I : Interface} {E A S : Type}

/-- Lift one cursor segment into a recursive body. Return the segment's
result, or yield its optional event before using the recursive
continuation at the successor checkpoint. -/
def body (m : Move I E S A) (go : S → Res I E A) (s : S) : Res I E A := do
  match ← Res.lift (m s) with
  | .inl a => pure a
  | .inr (event,t) => Res.pause event (go t)

/-- For every cursor, {name}`body` is {name}`Res.Guarded`. If two
recursive continuations agree at a depth for every state, the two
bodies agree at depth one greater for every state.
Use {name}`Res.bind_congr`. A return ignores the recursive continuation,
and a yield uses it at one smaller depth. -/
theorem guarded_loop (m : Move I E S A) : Res.Guarded (body m) := by
  intro n p q h s
  apply Res.bind_congr rfl
  rintro (a|⟨event,t⟩)
  · rfl
  · simp [Res.pause,h]

/-- For every cursor, its function of unfoldings equals {name}`body`
applied to that function. Compare cuts at each state and depth. At
positive depth, both sides run the same segment and agree on its
return and yield branches. -/
theorem loop_unfold (m : Move I E S A) : unfold m = body m (unfold m) := by
  funext s
  ext n
  cases n with
  | zero => rfl
  | succ n =>
    unfold body
    change observe m (n+1) s = Res.chain _ (n+1) _
    simp only [observe,Res.lift,Res.chain,Program.bind_assoc]
    congr 1
    funext x
    rcases x with a | ⟨event,t⟩ <;> rfl

/-- For every cursor, its function of unfoldings equals the guarded
fixed point of {name}`body`. Apply {name}`Res.unique` to
{name}`loop_unfold`. -/
theorem loop_eq (m : Move I E S A) :
    unfold m = Res.fix (body m) (guarded_loop m) :=
  Res.unique _ _ _ (loop_unfold m)

/-- For every {name}`Slice.Step`, budget, and starting state, driving
its {name}`silent` cursor gives the same program as taking a slice
and attaching an empty event list to its result or checkpoint.
Induct on the budget. A return agrees directly, and a yield emits
nothing and continues at the successor checkpoint. -/
theorem silent_eq (p : Slice.Step I S A) (n : Nat) (s : S) :
    drive (silent (E := E) p) n s =
      (Slice.take p n s).bind fun x => .ret ([],x) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [drive,silent,Slice.take,Program.bind_assoc,Program.bind_assoc]
    congr 1
    funext x
    cases x with
    | inl a => rfl
    | inr t => simp [Program.bind,ih,Program.bind_assoc]

end BelayFoundations.Resumption
