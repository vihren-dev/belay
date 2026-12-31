import BelayFoundations.Slice

set_option doc.verso true

/-! A cut observes up to its depth in finite segments. Each segment can
return, yield, or reach a program gap. Both silent and emitting yields
mark scheduling boundaries. -/
namespace BelayFoundations.Resumption
open BelayFoundations.Exec
variable {I : Interface} {E A B C : Type}

/-- Observe up to a given number of finite segments. At depth zero the only
observation is {lean}`()`. Each positive depth exposes one {name}`Program`.
Its return is either a final result or a yield with an optional event
and a cut of depth one less. -/
abbrev Cut (I : Interface) (E A : Type) : Nat → Type
  | 0 => Unit
  | n+1 => Program I (A ⊕ (Option E × Cut I E A n))

/-- Drop the last segment from every branch of a cut. For example,
shortening a one-segment cut gives {lean}`()`. -/
def shorten : (n : Nat) → Cut I E A (n+1) → Cut I E A n
  | 0, _ => ()
  | n+1, p => p.bind fun
    | .inl a => .ret (.inl a)
    | .inr (e,t) => .ret (.inr (e,shorten n t))

/-- Represent a computation by compatible cuts of every finite depth.
Use a cut of depth one to inspect its first segment. -/
structure Res (I : Interface) (E A : Type) where
  /-- The finite observation at each depth. At depth zero the only cut
  is {lean}`()`. -/
  cut : (n : Nat) → Cut I E A n
  /-- For every depth, applying {name}`shorten` to the cut one depth
  greater gives the cut at that depth. -/
  agrees : ∀ n, shorten n (cut (n+1)) = cut n

namespace Res
/-- Two resumptions are equal if their cuts agree at every depth.
Function extensionality equates the cut fields, and proof irrelevance
equates the compatibility proofs. -/
@[ext] theorem ext {p q : Res I E A} (h : ∀ n, p.cut n = q.cut n) : p = q := by
  cases p; cases q; cases funext h; rfl

/-- Return a result in the current segment. Use this for an immediate
result with zero yields. -/
def now (a : A) : Res I E A where
  cut
    | 0 => ()
    | _+1 => .ret (.inl a)
  agrees n := by cases n <;> rfl

/-- Yield once, then resume the given computation. Pass
{lean}`none : Option Unit` for a silent yield when the event type is
{lean}`Unit`, or supply an event using {name}`Option.some`. -/
def pause (e : Option E) (p : Res I E A) : Res I E A where
  cut
    | 0 => ()
    | n+1 => .ret (.inr (e,p.cut n))
  agrees n := by
    cases n with
    | zero => rfl
    | succ n => simp [shorten, Program.bind, p.agrees]

/-- Sequence a cut with a continuation at each return. A return uses
the continuation at the current depth, and a yield spends one unit of
depth. At depth zero, return {lean}`()`. -/
def chain (f : A → Res I E B) : (n : Nat) → Cut I E A n → Cut I E B n
  | 0, _ => ()
  | n+1, p => p.bind fun
    | .inl a => (f a).cut (n+1)
    | .inr (e,t) => .ret (.inr (e,chain f n t))

/-- For every continuation, depth, and cut of depth one greater,
shortening the result of {name}`chain` gives the same cut as shortening
the input before chaining.
Induct on depth. At a return, use compatibility of the continuation's
cuts. At a yield, use the induction hypothesis. -/
theorem shorter_chain (f : A → Res I E B) (n : Nat) (t : Cut I E A (n+1)) :
    shorten n (chain f (n+1) t) = chain f n (shorten n t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [chain,shorten,Program.bind_assoc]
    congr 1
    funext x
    rcases x with a | ⟨e,u⟩
    · exact (f a).agrees (n+1)
    · simp [Program.bind]; exact ih u

/-- After the first computation returns, start the continuation in
the same segment. Use {name}`pause` to place a yield between them. -/
def bind (p : Res I E A) (f : A → Res I E B) : Res I E B where
  cut n := chain f n (p.cut n)
  agrees n := by rw [shorter_chain,p.agrees]

/-- Use {name}`now` for pure results and {name}`bind` for sequencing. -/
instance : Monad (Res I E) where
  pure := now
  bind := bind

/-- For every depth and cut at that depth, chaining with
{name}`now` preserves the cut.
Induct on depth and compare the continuation at each return or yield. -/
theorem chain_now (n : Nat) (t : Cut I E A n) :
    chain (fun a => now a) n t = t := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [chain]
    apply Eq.trans _ (Program.bind_ret t)
    congr 1
    funext x
    rcases x with a | ⟨e,u⟩
    · rfl
    · simp [ih]

/-- For every pair of continuations, depth, and cut, chaining the
continuations in order gives the same cut as chaining once with their
composition by {name}`bind`.
Induct on depth. Associativity of {name}`Program.bind` exposes the
same result branches, and the induction hypothesis handles yields. -/
theorem chain_assoc (f : A → Res I E B) (g : B → Res I E C)
    (n : Nat) (t : Cut I E A n) :
    chain g n (chain f n t) = chain (fun a => bind (f a) g) n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain,chain,Program.bind_assoc]
    congr 1
    funext x
    rcases x with a | ⟨e,u⟩
    · rfl
    · simp [Program.bind,ih]

/-- Use cut equality to prove the monad laws. In each cut, binding
with {name}`now` on the right preserves the cut, binding it on the left
applies the continuation immediately, and nested bindings associate. -/
instance : LawfulMonad (Res I E) := LawfulMonad.mk' _
  (id_map := fun p => ext fun n => chain_now n (p.cut n))
  (pure_bind := fun a f => ext fun n => by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ n => rfl)
  (bind_assoc := fun p f g => ext fun n => chain_assoc f g n (p.cut n))

/-- Run a finite {name}`Program` as one segment. For example, a program
that reads several questions can run all of those reads in the segment. -/
def lift (p : Program I A) : Res I E A where
  cut
    | 0 => ()
    | _+1 => p.bind (fun a => .ret (.inl a))
  agrees n := by
    cases n with
    | zero => rfl
    | succ n => simp [shorten,Program.bind_assoc,Program.bind]

/-- For every finite program and finite continuation, lifting their
{name}`Program.bind` gives the same resumption as lifting them
individually and sequencing them with {name}`bind`.
Compare the cuts. At positive depth, associativity of
{name}`Program.bind` puts both sides in the same form. -/
theorem lift_bind (p : Program I A) (k : A → Program I B) :
    lift (E := E) (p.bind k) = (lift p >>= fun a => lift (k a)) := by
  ext n
  cases n with
  | zero => rfl
  | succ n =>
    change _ = chain _ (n+1) _
    simp [lift,chain,Program.bind_assoc,Program.bind]

/-- For every optional event, resumption, and continuation, applying
{name}`bind` after {name}`pause` equals pausing with the same event
before the bound computation. Compare the cuts at zero and successor
depths. -/
theorem pause_bind (e : Option E) (p : Res I E A) (k : A → Res I E B) :
    (pause e p >>= k) = pause e (p >>= k) := by
  ext n
  cases n <;> rfl

end Res
end BelayFoundations.Resumption
