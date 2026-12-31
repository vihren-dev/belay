import BelayFoundations.Resumption.Scheduling

set_option doc.verso true

/-! Schedule two resumptions through their cuts. When both resumptions
come from cursors, their interleaved cursors give the same cut at every
depth. -/
namespace BelayFoundations.Resumption.Schedule
open BelayFoundations.Exec
variable {I : Interface} {E S T : Type}

/-- Store a task's cut at a given depth. Use an absent cut for a
retired task. -/
abbrev Task (I : Interface) (E : Type) (n : Nat) := Option (Cut I E Unit n)

/-- Use one segment of an active task's cut. A return yields silently
and passes an absent task to the scheduler continuation. A yield
preserves the event and passes the remaining task cut. -/
def act {n : Nat} (p : Cut I E Unit (n+1))
    (next : Task I E n → Cut I E Unit n) : Cut I E Unit (n+1) :=
  p.bind fun
    | .inl () => .ret (.inr (none,next none))
    | .inr (e,t) => .ret (.inr (e,next (some t)))

/-- Combine two optional task cuts at the given depth and dispatch
counter. At depth zero return {lean}`()`. At positive depth with
both tasks retired, return immediately. Otherwise advance the only
active task or run the selection program to choose between two
active tasks. True selects the left task. Shorten the unselected
cut to match the remaining depth. This shortening spends no task
segment. -/
def mix (choose : Nat → Program I Bool) :
    (n : Nat) → Nat → Task I E n → Task I E n → Cut I E Unit n
  | 0, _, _, _ => ()
  | _+1, _, none, none => .ret (.inl ())
  | n+1, i, some a, none => act a fun s => mix choose n (i+1) s none
  | n+1, i, none, some b => act b fun t => mix choose n (i+1) none t
  | n+1, i, some a, some b => (choose i).bind fun pick =>
    if pick then act a fun s => mix choose n (i+1) s (some (shorten n b))
    else act b fun t => mix choose n (i+1) (some (shorten n a)) t

variable (choose : Nat → Program I Bool)

/-- For every selection program, depth, dispatch counter, and pair
of optional cuts one depth greater, shortening {name}`mix` gives
the same cut as mixing the individually shortened active cuts.
Induct on depth and split by which tasks are active. If both are
active, compare the branches of the same selection program. In
each dispatched branch the remaining cuts agree by induction. -/
theorem shorter_mix (n i : Nat) (a b : Task I E (n+1)) :
    shorten n (mix choose (n+1) i a b) =
      mix choose n i (a.map (shorten n)) (b.map (shorten n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases a <;> cases b
    · rfl
    · rw [mix,Option.map_none,Option.map_some]
      conv => rhs; rw [mix]
      simp only [act,shorten,Program.bind_assoc]
      congr 1
      funext x
      rcases x with _|⟨e,t⟩ <;> simp [Program.bind,ih]
    · rw [mix,Option.map_none,Option.map_some]
      conv => rhs; rw [mix]
      simp only [act,shorten,Program.bind_assoc]
      congr 1
      funext x
      rcases x with _|⟨e,t⟩ <;> simp [Program.bind,ih]
    · rw [mix,shorten,Program.bind_assoc,Option.map_some,Option.map_some,mix]
      congr 1
      funext pick
      cases pick <;> simp only [Bool.false_eq_true,ite_false,ite_true,act,shorten,Program.bind_assoc]
      all_goals
        congr 1
        funext x
        rcases x with _|⟨e,t⟩ <;> simp [Program.bind,ih]

/-- Interleave two resumptions, starting both active at counter zero.
Use a constant selection program for a fixed choice at every
contested dispatch, or ask a question in the selection program. -/
def parallel (p q : Res I E Unit) : Res I E Unit where
  cut n := mix choose n 0 (some (p.cut n)) (some (q.cut n))
  agrees n := by simp [shorter_mix,p.agrees,q.agrees]

/-- For every cursor, depth, and state, shortening the next cut gives
the current cut. Use compatibility of the cursor's {name}`unfold`. -/
theorem less (p : Move I E S Unit) (n : Nat) (s : S) :
    shorten n (observe p (n+1) s) = observe p n s := (unfold p s).agrees n

/-- For every selection program, pair of cursors, depth, counter, and
optional cursor checkpoints, observing {name}`interleave` equals
applying {name}`mix` to the optional cuts obtained from those
checkpoints at the same depth and counter.
Induct on depth. In the case with two active tasks, use {name}`less`
to match the shorter observation of the task that did not advance.
Then compare the dispatched branches using the induction hypothesis. -/
theorem mix_eq (p : Move I E S Unit) (q : Move I E T Unit)
    (n i : Nat) (a : Option S) (b : Option T) :
    observe (interleave choose p q) n (i,a,b) =
      mix choose n i (a.map (observe p n)) (b.map (observe q n)) := by
  induction n generalizing i a b with
  | zero => rfl
  | succ n ih =>
    cases a <;> cases b
    · rfl
    · simp only [observe,interleave,Option.map,mix,act,dispatch,Program.bind_assoc]
      congr 1
      funext x
      rcases x with _|⟨e,t⟩ <;> simp [Program.bind,ih]
    · simp only [observe,interleave,Option.map,mix,act,dispatch,Program.bind_assoc]
      congr 1
      funext x
      rcases x with _|⟨e,t⟩ <;> simp [Program.bind,ih]
    · rw [observe,interleave,Program.bind_assoc,Option.map_some,Option.map_some,mix]
      congr 1
      funext pick
      cases pick <;> simp only [Bool.false_eq_true,ite_false,ite_true,less]
      all_goals
        simp only [act,dispatch,observe,Program.bind_assoc]
        congr 1
        funext x
        rcases x with _|⟨e,t⟩ <;> simp [Program.bind,ih]

/-- For every selection program, pair of cursors, and their starting
states, unfolding their {name}`interleave` from {name}`both` equals
{name}`parallel` of the individual unfoldings. Apply {name}`mix_eq`
at each depth with both tasks active and counter zero. -/
theorem implements (p : Move I E S Unit) (q : Move I E T Unit) (s : S) (t : T) :
    unfold (interleave choose p q) (both s t) =
      parallel choose (unfold p s) (unfold q t) :=
  Res.ext fun n => mix_eq choose p q n 0 (some s) (some t)

end BelayFoundations.Resumption.Schedule
