import BelayFoundations.Resumption.Cursor

set_option doc.verso true

/-! Collect finite observations, stop at an accepted event, or check for
cancellation before a producer segment. -/
namespace BelayFoundations.Resumption
open BelayFoundations.Exec
variable {I : Interface} {E A S : Type}

/-- Run a cut as one {name}`Program` that returns the emitted events
in order and an optional result. An absent result marks the end of the
cut before a return. A silent yield contributes zero events. -/
def collect : (n : Nat) → Cut I E A n → Program I (List E × Option A)
  | 0, _ => .ret ([],none)
  | n+1, p => p.bind fun
    | .inl a => .ret ([],some a)
    | .inr (e,t) => (collect n t).bind fun out => .ret (e.toList ++ out.1,out.2)

/-- Convert a result or checkpoint into an optional result while
keeping the events. Use this when the caller can discard a checkpoint. -/
def forget (v : List E × (A ⊕ S)) : List E × Option A :=
  (v.1, v.2.elim some (fun _ => none))

/-- For every cursor, checkpoint, and depth, collecting its cut equals
driving it with that budget and dropping the checkpoint with
{name}`forget`. The two sides are equal as programs, including their
questions and gaps.
Induct on depth. Returns agree directly, and a yield prepends the same
optional event to the result of the induction hypothesis. -/
theorem collect_eq (p : Move I E S A) (s : S) (n : Nat) :
    collect n ((unfold p s).cut n) =
      (drive p n s).bind fun out => .ret (forget out) := by
  change collect n (observe p n s) = _
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [observe, collect, drive, Program.bind_assoc, Program.bind_assoc]
    congr 1
    funext y
    rcases y with a|⟨e,t⟩
    · rfl
    · simp [Program.bind,ih,Program.bind_assoc,forget]

/-- Turn each program return or syntax gap into a returned
{name}`End`. This lets a caller report a reached gap alongside
information it collected earlier. -/
def capture {X : Type} : Program I X → Program I (End X)
  | .ret a => .ret (.value a)
  | .gap why => .ret (.gap why)
  | .ask q k => .ask q fun b => capture (k b)

/-- For every program and world, running {name}`capture` gives a
returned {name}`End` equal to running the original program in that
world. A reached gap becomes a value containing the same gap reason.
Induct over the program and use the induction hypothesis at the
world's answer to a question. -/
theorem captured {X : Type} (p : Program I X) (w : World I) :
    run w (capture p) = .value (run w p) := by
  induction p with
  | ret | gap => rfl
  | ask q _ ih => exact ih (w q)

/-- Wrap a cursor so that ordinary returns and reached syntax gaps
become returned {name}`End` values. Use this with {name}`drive` to keep
earlier emissions when a step reaches a syntax gap. A gap introduced
by an interpreter while answering a question can still bypass this
wrapper. -/
def protect (p : Move I E S A) : Move I E S (End A) := fun s =>
  (capture (p s)).bind fun
    | .gap why => .ret (.inl (.gap why))
    | .value (.inl a) => .ret (.inl (.value a))
    | .value (.inr more) => .ret (.inr more)

/-- Feed events to a sink that carries an accumulator. On an event,
the sink returns {name}`Sum.inl` with the accumulator to stop, or
{name}`Sum.inr` with the accumulator to continue. A silent yield keeps
the accumulator. The resulting step returns the accumulator with an
absent result on a sink stop or with the producer's result on a
producer return. -/
def consume {B : Type} (p : Move I E S A) (sink : B → E → B ⊕ B) :
    Slice.Step I (B × S) (B × Option A) := fun (b,s) =>
  (p s).bind fun
    | .inl a => .ret (.inl (b,some a))
    | .inr (none,t) => .ret (.inr (b,t))
    | .inr (some e,t) => match sink b e with
      | .inl b' => .ret (.inl (b',none))
      | .inr b' => .ret (.inr (b',t))

/-- For any positive budget, if the next producer segment is an
immediate return carrying a yield with an event, and the sink stops
on that event, then {name}`Slice.take` on {name}`consume` immediately
returns the sink's accumulator and an absent producer result.
The equality requires the given immediate program return and sink
response. Unfold the first slice step and substitute both premises. -/
theorem stop_here {B : Type} (p : Move I E S A) (sink : B → E → B ⊕ B)
    (b b' : B) (s t : S) (e : E) (n : Nat)
    (out : p s = .ret (.inr (some e,t))) (halt : sink b e = .inl b') :
    Slice.take (consume p sink) (n+1) (b,s) = .ret (.inl (b',none)) := by
  rw [Slice.take]
  simp [consume,out,Program.bind,halt]

/-- Check a stop program at the start of each segment. If it returns
true, finish with an absent result. If it returns false, run the segment
and keep its yield or wrap its result in {name}`Option.some`. A gap in
the stop program propagates before the producer runs. -/
def cancel (p : Move I E S A) (stop : S → Program I Bool) : Move I E S (Option A) :=
  fun s => (stop s).bind fun b => if b then .ret (.inl none) else
    (p s).bind fun
      | .inl a => .ret (.inl (some a))
      | .inr t => .ret (.inr t)

/-- For every cursor, stop program, and checkpoint, if the stop program
at that checkpoint is an immediate return of true, then
{name}`cancel` returns immediately with an absent result.
Substitute the stop program and simplify {name}`Program.bind`. -/
theorem cancelled (p : Move I E S A) (stop : S → Program I Bool) (s : S)
    (h : stop s = .ret true) : cancel p stop s = .ret (.inl none) := by
  simp [cancel,h,Program.bind]

end BelayFoundations.Resumption
