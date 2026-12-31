import BelayFoundations.Observation.Linear

/-!
Sequential callers can use terminal outcomes as their view. This view
forgets the observation budget and intermediate events.
-/
set_option doc.verso true

namespace BelayFoundations.Obs
open Resumption BelayFoundations.Exec
variable {I : Interface} {E A B : Type} {L R : Sem I}

/--
If the shortened cut shows a trace with a terminal outcome, the original
cut shows that same trace with one extra unit of depth. Induct on the
original depth. The terminal hypothesis excludes waiting, and a yield
applies the induction hypothesis to the residual.
-/
theorem grow {n : Nat} {t : Trace E A} {p : Cut I E A (n+1)} {o : End A}
    (h : Shows L n (shorten n p) t) (terminal : (visible t).2 = some o) :
    Shows L (n+1) p t := by
  induction n generalizing t with
  | zero =>
    change t = .waiting at h
    subst t
    cases terminal
  | succ n ih =>
    rw [shorten] at h
    obtain ⟨z,hz,rest⟩ := peel.mp h
    obtain ⟨x,hx,eq⟩ := (L.bind _ _ _).mp hz
    rcases x with (a|⟨e,k⟩)|s
    · obtain rfl := (L.ret _ _).mp eq
      cases rest
      exact hx
    · obtain rfl := (L.ret _ _).mp eq
      cases rest with
      | more _ ht => exact ⟨k,hx,ih ht terminal⟩
    · change End.gap s = z at eq
      subst z
      cases rest
      exact hx

/--
If a cut of a resumption shows a terminal trace, the cut of that same
resumption at the original depth plus any extra depth shows the same trace.
Induct on the extra depth using coherence of cuts and {name}`grow`.
-/
theorem later {n : Nat} {t : Trace E A} {p : Res I E A} {o : End A}
    (h : Shows L n (p.cut n) t) (terminal : (visible t).2 = some o) (extra : Nat) :
    Shows L (n+extra) (p.cut (n+extra)) t := by
  induction extra with
  | zero => exact h
  | succ extra ih =>
    rw [← Nat.add_assoc]
    apply grow _ terminal
    rw [p.agrees]
    exact ih

/--
Test whether an initial outcome can lead to the requested terminal outcome.
For a gap, require that the requested outcome is the same gap. For a value,
require that the continuation for that value admits the requested outcome.
-/
def Then (L : Sem I) (f : A → Res I E B) (o : End B) : End A → Prop
  | .gap why => End.gap why = o
  | .value a => ends L (f a) o

/--
If a splice yields a terminal trace with the requested outcome, its initial
trace also has a terminal outcome and that outcome satisfies {name}`Then`.
Induct on the splice. Waiting is impossible, while a gap or return gives
the corresponding branch of {name}`Then`.
-/
theorem separate {n : Nat} {x : Trace E A} {y : Trace E B}
    {f : A → Res I E B} {o : End B} (h : Splice L f n x y) (hy : (visible y).2 = some o) :
    ∃ a, (visible x).2 = some a ∧ Then L f o a := by
  induction h with
  | waiting => cases hy
  | gap tag => exact ⟨.gap tag,rfl,Option.some.inj hy⟩
  | done a ok => exact ⟨.value a,rfl,(_, _),ok,hy⟩
  | more _ _ ih => exact ih hy

/--
If an initial cut shows a trace with a terminal outcome that satisfies
{name}`Then`, some extra depth and some target trace give a splice with the
requested terminal outcome. Induct on the initial trace, allowing an
arbitrary depth and cut that show it. At a returned value, extend the
continuation's terminal witness with {name}`later`.
-/
theorem join {n : Nat} {x : Trace E A} {p : Res I E A} {f : A → Res I E B}
    {a : End A} {o : End B} (h : Shows L n (p.cut n) x)
    (hx : (visible x).2 = some a) (post : Then L f o a) :
    ∃ extra y, Splice L f (n+extra) x y ∧ (visible y).2 = some o := by
  suffices general : ∀ (m : Nat) (c : Cut I E A m), Shows L m c x →
      ∃ extra y, Splice L f (m+extra) x y ∧ (visible y).2 = some o from general n _ h
  clear h
  induction x with
  | waiting => cases hx
  | gap s =>
    cases hx
    intro m c yes
    cases m with
    | zero => cases yes
    | succ m => exact ⟨0,.gap s,.gap s,congrArg some post⟩
  | done b =>
    cases hx
    intro m c yes
    cases m with
    | zero => cases yes
    | succ m =>
      obtain ⟨⟨d,y⟩,ok,hy⟩ := post
      refine ⟨d,y,?_,hy⟩
      rw [show m+1+d = d+m+1 by omega]
      exact .done b (later (p := f b) (n := d) ok hy (m+1))
  | more e t ih =>
    intro m c yes
    cases m with
    | zero => cases yes
    | succ m =>
      obtain ⟨k,_,ht⟩ := yes
      obtain ⟨extra,y,hj,hy⟩ := ih hx m k ht
      refine ⟨extra,.more e y,?_,hy⟩
      rw [Nat.succ_add]
      exact .more e hj

/--
The bound computation admits the requested terminal outcome exactly when
the initial computation admits an outcome that either is the same gap or
is a value whose continuation admits the requested terminal outcome.
Use {name}`split_trace` and {name}`separate` in the forward direction. In the
reverse direction, use {name}`join` to arrange sufficient depth before
reassembling the trace.
-/
theorem ends_bind (p : Res I E A) (f : A → Res I E B) (o : End B) :
    ends L (p >>= f) o ↔ ∃ a, ends L p a ∧ Then L f o a := by
  constructor
  · rintro ⟨⟨n,y⟩,ok,hy⟩
    obtain ⟨x,hx,hjoin⟩ := (split_trace (L := L) f n (p.cut n) y).mp ok
    obtain ⟨a,ha,post⟩ := separate hjoin hy
    exact ⟨a,⟨(n,x),hx,ha⟩,post⟩
  · rintro ⟨a,⟨⟨n,x⟩,ok,hx⟩,post⟩
    obtain ⟨d,y,hjoin,hy⟩ := join (p := p) (n := n) (x := x) ok hx post
    refine ⟨(n+d,y),?_,hy⟩
    exact (split_trace (L := L) f _ (p.cut _) y).mpr
      ⟨x,later (p := p) (n := n) ok hx d,hjoin⟩

/--
Assume inclusion of the initial terminal outcomes and, for every input
value, inclusion of the corresponding continuation terminal outcomes.
Then every terminal outcome of the left bound computation occurs for the
right bound computation. Use {name}`ends_bind` to transfer the initial
outcome and the postcondition for that outcome.
-/
theorem terminal_bind {p q : Res I E A} {f g : A → Res I E B}
    (pq : ∀ o, ends L p o → ends R q o) (fg : ∀ a o, ends L (f a) o → ends R (g a) o) :
    ∀ o, ends L (p >>= f) o → ends R (q >>= g) o := by
  intro o h
  obtain ⟨a,ha,post⟩ := (ends_bind _ _ _).mp h
  apply (ends_bind _ _ _).mpr
  refine ⟨a,pq a ha,?_⟩
  cases a with
  | gap s => exact post
  | value b => exact fg b _ post

end BelayFoundations.Obs
