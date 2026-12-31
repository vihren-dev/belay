import BelayFoundations.Observation.Traces

/-!
Forward simulation is preserved by shortening cuts, adding guards, sequencing,
and building guarded fixed points.
-/
set_option doc.verso true

namespace BelayFoundations.Obs
open Resumption BelayFoundations.Exec
variable {I : Interface} {E A B X : Type} {L R : Sem I}

/--
If two cuts simulate at the successor depth, shortening both gives simulation
at the smaller depth. Induct on the depth. The interpreter's sequencing law
matches the same outcomes while the induction hypothesis shortens each
matched residual.
-/
theorem shorter (n : Nat) {p q : Cut I E A (n+1)} (h : Sim L R (n+1) p q) :
    Sim L R n (shorten n p) (shorten n q) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [shorten,shorten,Sim]
    apply follow h
    intro x y m
    cases m with
    | done a => exact returns (.done a)
    | next e sub => exact returns (.next e (ih sub))

/--
If two cuts simulate at depth n, the corresponding resumptions preceded by
the same optional event simulate at depth n + 1. Both guards return a yield,
so relate the yields using the given residual match.
-/
theorem pause {p q : Res I E A} {n : Nat} (e : Option E)
    (h : Sim L R n (p.cut n) (q.cut n)) :
    Sim L R (n+1) ((Res.pause e p).cut (n+1)) ((Res.pause e q).cut (n+1)) :=
  returns (.next e h)

/--
If two initial cuts simulate at the given depth and the two continuations
simulate at that depth for every input value, chaining the cuts to their
respective continuations preserves simulation. In the proof, a return
uses the continuation hypothesis and a yield shortens it for the
induction on depth. The interpreter's sequencing law propagates gaps.
-/
theorem chain (f g : A → Res I E B) (n : Nat) {p q : Cut I E A n}
    (h : Sim L R n p q)
    (k : ∀ a, Sim L R n ((f a).cut n) ((g a).cut n)) :
    Sim L R n (Res.chain f n p) (Res.chain g n q) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Res.chain,Res.chain,Sim]
    apply follow h
    intro x y m
    cases m with
    | done a => exact k a
    | next e sub =>
      apply returns
      apply Layer.next
      apply ih sub
      intro a
      have z := shorter n (k a)
      rw [(f a).agrees,(g a).agrees] at z
      exact z

/--
If the initial resumptions simulate at every depth and the continuations
simulate at every depth for each input value, their bound resumptions
simulate at every depth. Apply {name}`chain` separately at each depth.
-/
theorem bind {p q : Res I E A} {f g : A → Res I E B}
    (h : Strong L R p q) (k : ∀ a, Strong L R (f a) (g a)) :
    Strong L R (p >>= f) (q >>= g) :=
  fun n => chain f g n (h n) (fun a => k a n)

/--
Assume both bodies are guarded. Also assume that for every depth and pair
of recursive calls, simulation at that depth at every input gives
simulation of the two bodies at the next depth at every input. Then for the
given input the two fixed points simulate at every finite depth. Induct on
depth and unfold the fixed-point equations at the successor step.
-/
theorem fix {F G : (X → Res I E A) → X → Res I E A}
    (f : Res.Guarded F) (g : Res.Guarded G)
    (respect : ∀ n p q,
      (∀ x, Sim L R n ((p x : Res I E A).cut n) ((q x : Res I E A).cut n)) →
      ∀ x, Sim L R (n+1) ((F p x).cut (n+1)) ((G q x).cut (n+1))) (x : X) :
    Strong L R (Res.fix F f x) (Res.fix G g x) := by
  intro n
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [Res.equation F f, Res.equation G g]
    exact respect n _ _ ih x

/--
If every admitted outcome of the left finite program has a matching right
outcome with the same value or gap reason, lifting the programs into
resumptions gives simulation at every depth. At a positive depth, use
the one-segment match and convert matched values to matched returns.
-/
theorem lift {p q : Program I A} (h : Supports L R Eq p q) :
    Strong L R (Res.lift (E := E) p) (Res.lift q) := by
  intro n
  cases n with
  | zero => trivial
  | succ n =>
    simp only [Res.lift,Sim]
    apply follow h
    rintro a _ rfl
    exact returns (.done a)

end BelayFoundations.Obs
