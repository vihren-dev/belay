import BelayFoundations.Observation.Composition

/-!
Timed trace inclusion supports sequential substitution. The match for a
finite trace can depend on the entire observed trace.
-/
set_option doc.verso true

namespace BelayFoundations.Obs
open Resumption BelayFoundations.Exec
variable {I : Interface} {E A B : Type} {L R : Sem I}

/--
Describe a trace from the result of its first segment. A gap or return gives
the corresponding terminal trace. A yield gives a trace with the same
optional event and a tail shown by the residual at the supplied depth.
-/
inductive Rest (L : Sem I) (n : Nat) :
    End (A ⊕ Option E × Cut I E A n) → Trace E A → Prop
  /-- The segment failed with the same gap reason as the trace. -/
  | gap (s) : Rest L n (.gap s) (.gap s)
  /-- The segment returned the value at the end of the trace. -/
  | done (a) : Rest L n (.value (.inl a)) (.done a)
  /-- The segment yielded the event and the residual shows the trace tail. -/
  | more (e : Option E) {k t} : Shows L n k t →
      Rest L n (.value (.inr (e,k))) (.more e t)

/--
At a positive depth, a cut shows a trace exactly when the interpreter
admits a first segment outcome whose {name}`Rest` is that trace. Check the
cases of the trace in one direction and of the rest witness in the other.
-/
theorem peel {n : Nat} {p : Cut I E A (n+1)} {t : Trace E A} :
    Shows L (n+1) p t ↔ ∃ z, L.ok p z ∧ Rest L n z t := by
  constructor
  · intro h
    cases t with
    | waiting => exact False.elim h
    | done a => exact ⟨_,h,.done a⟩
    | gap s => exact ⟨_,h,.gap s⟩
    | more e t =>
      obtain ⟨k,hk,h⟩ := h
      exact ⟨_,hk,.more e h⟩
  · rintro ⟨_,yes,rest⟩
    cases rest with
    | gap | done => exact yes
    | more _ h => exact ⟨_,yes,h⟩

/--
Describe how a trace of a sequential composition comes from the trace of
its initial computation.

* At depth zero the splice relates waiting to waiting.
* At positive depth an initial gap produces the same gap.
* At positive depth an initial return produces any trace shown by the
  continuation for the returned value at that depth.
* An initial yield preserves the optional event and splices the tails at
  the smaller depth.
-/
inductive Splice (L : Sem I) (f : A → Res I E B) :
    Nat → Trace E A → Trace E B → Prop
  /-- The observation stopped before a segment could run. -/
  | waiting : Splice L f 0 .waiting .waiting
  /-- The initial computation stopped at a gap before calling the continuation. -/
  | gap (s) {n} : Splice L f (n+1) (.gap s) (.gap s)
  /-- The continuation runs at the same positive depth after a return. -/
  | done (a) {n t} : Shows L (n+1) ((f a).cut (n+1)) t →
      Splice L f (n+1) (.done a) t
  /-- A yield consumes one layer and preserves the optional event. -/
  | more (e : Option E) {n x y} : Splice L f n x y →
      Splice L f (n+1) (.more e x) (.more e y)

/--
At each depth, a chain shows a target trace if and only if its initial cut
shows a trace that splices into the target trace with the specified
continuation. Induct on depth. At each positive depth use {name}`peel` and
the interpreter's sequencing law to expose the first outcome. A return
starts the continuation, a yield recurses on the residual, and a gap is
copied unchanged.
-/
theorem split_trace (f : A → Res I E B) (n : Nat) (p : Cut I E A n) (y : Trace E B) :
    Shows L n (Res.chain f n p) y ↔
      ∃ x, Shows L n p x ∧ Splice L f n x y := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro h
      change y = .waiting at h
      subst y
      exact ⟨_,rfl,.waiting⟩
    · rintro ⟨_,_,h⟩
      cases h; rfl
  | succ n ih =>
    rw [Res.chain,peel]
    constructor
    · rintro ⟨z,hz,rest⟩
      obtain ⟨w,ok,h⟩ := (L.bind _ _ _).mp hz
      rcases w with (a|⟨e,k⟩)|s
      · exact ⟨.done a,ok,.done a (peel.mpr ⟨_,h,rest⟩)⟩
      · obtain rfl := (L.ret _ _).mp h
        cases rest with
        | more _ htail =>
          obtain ⟨x,hx,hjoin⟩ := (ih k _).mp htail
          exact ⟨.more e x,⟨k,ok,hx⟩,.more e hjoin⟩
      · change End.gap s = z at h
        subst z
        cases rest
        exact ⟨.gap s,ok,.gap s⟩
    · rintro ⟨x,hx,hjoin⟩
      cases hjoin with
      | gap s => exact ⟨_,(L.bind _ _ _).mpr ⟨_,hx,rfl⟩,.gap s⟩
      | done a h =>
        obtain ⟨_,ok,tail⟩ := peel.mp h
        exact ⟨_,(L.bind _ _ _).mpr ⟨_,hx,ok⟩,tail⟩
      | more e h =>
        obtain ⟨k,ok,hk⟩ := hx
        refine ⟨_,(L.bind _ _ _).mpr ⟨_,ok,(L.ret _ _).mpr rfl⟩,.more e ?_⟩
        exact (ih k _).mpr ⟨_,hk,h⟩

/--
Assume inclusion of the initial timed traces and, for every input value,
inclusion of the corresponding continuation timed traces. Then every timed
trace of the left bound computation occurs for the right bound computation.
Use {name}`split_trace` to separate the initial witness from the
continuation. Transfer both and assemble them with the same splice.
-/
theorem linear_bind {f g : A → Res I E B} {p q : Res I E A}
    (pq : ∀ t, timed L p t → timed R q t)
    (fg : ∀ a t, timed L (f a) t → timed R (g a) t) :
    ∀ t, timed L (p >>= f) t → timed R (q >>= g) t := by
  rintro ⟨n,t⟩ h
  obtain ⟨x,hx,join⟩ := (split_trace (L := L) f n (p.cut n) t).mp h
  apply (split_trace (L := R) g n (q.cut n) t).mpr
  refine ⟨x,pq (n,x) hx,?_⟩
  clear hx h
  induction join with
  | waiting => exact .waiting
  | gap s => exact .gap s
  | done a h => exact .done a (fg a (_,_) h)
  | more e _ ih => exact .more e ih

end BelayFoundations.Obs
