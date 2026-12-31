import BelayFoundations.Resumption.Recursion

set_option doc.verso true

/-! Run a resumption by carrying a checkpoint between segments. The
checkpoint may store private choices and stable question addresses. -/
namespace BelayFoundations.Resumption
open BelayFoundations.Exec
variable {I : Interface} {E A B S : Type}

/-- Run one finite segment from a checkpoint. Return a result using
{name}`Sum.inl`, or use {name}`Sum.inr` to yield an optional event and
the next checkpoint. -/
abbrev Move (I : Interface) (E S A : Type) := S → Program I (A ⊕ (Option E × S))

/-- Observe a cursor from its current checkpoint up to the given
depth. Depth zero gives {lean}`()`. A yield includes a cut of the
successor checkpoint at depth one less. -/
def observe (p : Move I E S A) : (n : Nat) → S → Cut I E A n
  | 0, _ => ()
  | n+1, s => (p s).bind fun
    | .inl a => .ret (.inl a)
    | .inr (e,t) => .ret (.inr (e,observe p n t))

/-- Build the compatible family of cuts for a cursor from a starting
checkpoint. Use {name}`observe` when you only need one depth. -/
def unfold (p : Move I E S A) (s : S) : Res I E A where
  cut n := observe p n s
  agrees n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [observe,shorten,observe,Program.bind_assoc]
      congr 1
      funext a
      rcases a with a | ⟨e,t⟩
      · rfl
      · simp [Program.bind,ih]

/-- Adapt a {name}`Slice.Step` to a cursor. Each checkpoint becomes a
yield whose event is absent, and each result remains a result. -/
def silent (p : Slice.Step I S A) : Move I E S A := fun s =>
  (p s).bind fun
    | .inl a => .ret (.inl a)
    | .inr t => .ret (.inr (none,t))

/- A continuation can have a different private state type at each return value. -/
variable {T : A → Type}
variable (p : Move I E S A) (k : (a : A) → Move I E (T a) B) (start : (a : A) → T a)

/-- Run the selected continuation from its checkpoint. On a yield,
save both the left result and the new continuation checkpoint so the
same continuation can resume. -/
def right (a : A) (t : T a) : Program I (B ⊕ (Option E × (S ⊕ Sigma T))) :=
  (k a t).bind fun
    | .inl b => .ret (.inl b)
    | .inr (e,u) => .ret (.inr (e,.inr ⟨a,u⟩))

/-- Combine two cursor computations with dependent continuation state.
While the first cursor is active, store its checkpoint in {name}`Sum.inl`.
On a return, start the selected continuation in the same segment.
Store its checkpoints with their selecting result in {name}`Sum.inr`. -/
def sequence : Move I E (S ⊕ Sigma T) B
  | .inr ⟨a,t⟩ => right k a t
  | .inl s => (p s).bind fun
    | .inl a => right k a (start a)
    | .inr (e,t) => .ret (.inr (e,.inl t))

/-- For every depth, left result, and corresponding right checkpoint,
observing {name}`sequence` at that right checkpoint gives the same cut
as observing the selected continuation directly.
Induct on depth. A return agrees immediately, and a yield keeps the
same continuation for use in the induction hypothesis. -/
theorem right_eq (a : A) (n : Nat) (t : T a) :
    observe (sequence p k start) n (.inr ⟨a,t⟩) = observe (k a) n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [observe,sequence,right,Program.bind_assoc,observe]
    congr 1
    funext x
    rcases x with b | ⟨e,u⟩
    · rfl
    · simp [Program.bind,ih]

/-- For every pair of cursor computations with continuation starting
states and every left starting checkpoint, unfolding {name}`sequence`
gives the same resumption as sequencing their unfoldings by
{name}`Res.bind`.
Induct on depth. Use {name}`right_eq` at a left return and use the
induction hypothesis at a left yield. -/
theorem sequence_eq (s : S) :
    unfold (sequence p k start) (.inl s) =
      (unfold p s >>= fun a => unfold (k a) (start a)) := by
  ext n
  change observe _ n _ = Res.chain _ n (observe p n s)
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [observe,sequence,Program.bind_assoc,observe,Res.chain,Program.bind_assoc]
    congr 1
    funext x
    rcases x with a | ⟨e,t⟩
    · exact right_eq p k start a (n+1) (start a)
    · simp [Program.bind,ih]

/-- Run at most the given number of segments and collect the emitted
events in order. Return the final result or a checkpoint if the budget
runs out. A reached gap exits the program before it returns the event
list. Pull one segment at a time to keep earlier events across a later
gap. -/
def drive (m : Move I E S A) : Nat → S → Program I (List E × (A ⊕ S))
  | 0, s => .ret ([],.inr s)
  | n+1, s => (m s).bind fun
    | .inl a => .ret ([],.inl a)
    | .inr (e,s') => (drive m n s').bind fun out => .ret (e.toList ++ out.1,out.2)

/-- For every cursor, pair of budgets, and starting state, driving
with their sum gives the same program as driving with the first
budget and then doing one of the following.

* If the first part returns, keep its events and result.
* If the first part yields a checkpoint, drive from it with the second
  budget. Append the new events to the first list and return the new endpoint.

A gap in either part propagates through {name}`Program.bind`.
Induct on the first budget. At a yield, use the induction hypothesis
and associativity of event list concatenation. -/
theorem checkpoint (n m : Nat) (s : S) :
    drive p (n+m) s = (drive p n s).bind fun
      | (xs,.inl a) => .ret (xs,.inl a)
      | (xs,.inr t) => (drive p m t).bind fun out => .ret (xs ++ out.1,out.2) := by
  induction n generalizing s with
  | zero =>
    simp [drive,Program.bind]
    exact (Program.bind_ret _).symm
  | succ n ih =>
    rw [Nat.succ_add,drive,drive,Program.bind_assoc]
    congr 1
    funext z
    rcases z with a | ⟨e,t⟩
    · rfl
    · simp only [ih,Program.bind_assoc]
      congr 1
      funext y
      rcases y with ⟨xs,a|t⟩
      · rfl
      · simp [Program.bind,Program.bind_assoc,List.append_assoc]

end BelayFoundations.Resumption
