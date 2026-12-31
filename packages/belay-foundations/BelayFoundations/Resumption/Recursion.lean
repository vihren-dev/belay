import BelayFoundations.Resumption.Algebra

set_option doc.verso true

/-! A guarded equation has a unique solution at every depth, including for
    recursive calls with pending work after the return. -/
namespace BelayFoundations.Resumption.Res
open BelayFoundations.Exec
variable {I : Interface} {E A B X : Type}

/-- If two resumptions have equal cuts at depth one greater than the
given depth, their cuts at the given depth are equal. Apply
{name}`shorten` and use compatibility of both families of cuts. -/
theorem restrict {p q : Res I E A} {n : Nat} (h : p.cut (n+1) = q.cut (n+1)) :
    p.cut n = q.cut n :=
  p.agrees n ▸ q.agrees n ▸ congrArg (shorten n) h

/-- For any depth and pair of continuations, if their cuts at that
depth agree for every input, then applying {name}`chain` with either
continuation gives equal results for each cut at the same depth.
Induct on depth. Use the premise at a return and {name}`restrict`
to apply the induction hypothesis at a yield. -/
theorem chain_congr (f g : A → Res I E B) (n : Nat)
    (h : ∀ a, (f a).cut n = (g a).cut n) (p : Cut I E A n) :
    chain f n p = chain g n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain]
    congr 1
    funext x
    rcases x with a | ⟨e,t⟩
    · exact h a
    · simp [ih (fun a => restrict (h a)) t]

/-- Suppose two resumptions have equal cuts at a given depth and two
continuations have equal cuts at that depth for every input. Sequencing
the corresponding pairs with {name}`bind` gives equal cuts at that depth.
Use the equality of the first cuts, then apply {name}`chain_congr`. -/
theorem bind_congr {f g : A → Res I E B} {n : Nat} {p q : Res I E A}
    (hp : p.cut n = q.cut n) (hk : ∀ a, (f a).cut n = (g a).cut n) :
    (p >>= f).cut n = (q >>= g).cut n := by
  change chain f n (p.cut n) = chain g n (q.cut n)
  rw [hp]
  exact chain_congr f g n hk _

/-- For each depth and each pair of input functions, if the input cuts
agree at that depth for every argument, applying the body to each
function gives equal cuts one depth greater for every argument.
For example, wrapping each recursive call in {name}`pause` can satisfy
this condition even if the yield carries no event. -/
def Guarded (F : (X → Res I E A) → X → Res I E A) : Prop :=
  ∀ n p q, (∀ x, (p x).cut n = (q x).cut n) →
    ∀ x, (F p x).cut (n+1) = (F q x).cut (n+1)

variable (F : (X → Res I E A) → X → Res I E A)

/-- Unfold a recursive body the given number of times. At zero, use
a gap as a placeholder. With a guarded body, the cut at the unfolding
depth hides the placeholder. -/
def iterate : Nat → X → Res I E A
  | 0 => fun _ => lift (.gap "unobservable")
  | n+1 => F (iterate n)

/-- If the body is {name}`Guarded`, then for any depth and argument,
the cut at that depth agrees between that many unfoldings and one
additional unfolding.
Induct on depth. The guarding premise lifts the induction hypothesis
to the next depth. -/
theorem settles (g : Guarded F) (n : Nat) (x : X) :
    (iterate F (n+1) x).cut n = (iterate F n x).cut n := by
  induction n generalizing x with
  | zero => exact Subsingleton.elim _ _
  | succ n ih => exact g n _ _ ih x

/-- Build a resumption for each argument of a guarded body. Its cut at
depth zero is {lean}`()`, and its cut at each depth comes from the same
number of unfoldings by {name}`iterate`. -/
def fix (g : Guarded F) (x : X) : Res I E A where
  cut n := (iterate F n x).cut n
  agrees n := ((iterate F (n+1) x).agrees n).trans (settles F g n x)

/-- For any {name}`Guarded` body, its function of fixed-point
resumptions equals the body applied to that function.
Compare cuts by depth. At positive depth, use guardedness to replace
the finite unfolding with the fixed point in the recursive argument. -/
theorem equation (g : Guarded F) : fix F g = F (fix F g) := by
  funext x
  ext n
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n => exact g n (iterate F n) (fix F g) (fun _ => rfl) x

/-- For any {name}`Guarded` body and any resumption-valued function, if
the function equals the body applied to it, then the function equals
{name}`fix` for that body.
Induct on depth for all arguments together. Guardedness compares the
successor cuts once both functions are rewritten with their equations. -/
theorem unique (g : Guarded F) (p : X → Res I E A) (h : p = F p) :
    p = fix F g := by
  suffices eq : ∀ n x, (p x).cut n = (fix F g x).cut n by
    exact funext fun x => ext fun n => eq n x
  intro n
  induction n with
  | zero => exact fun _ => Subsingleton.elim _ _
  | succ n ih =>
    intro x
    calc
      _ = (F p x).cut (n+1) := congrArg (fun v => (v x).cut (n+1)) h
      _ = _ := g n p (fix F g) ih x |>.trans
        (congrArg (fun v => (v x).cut (n+1)) (equation F g).symm)

end BelayFoundations.Resumption.Res
