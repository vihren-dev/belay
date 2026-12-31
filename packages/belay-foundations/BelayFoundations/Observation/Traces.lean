import BelayFoundations.Observation.Simulation

/-!
A timed trace records one finite path. It includes every yield, even silence,
and retains the events before a gap.
-/
set_option doc.verso true

namespace BelayFoundations.Obs
open Resumption BelayFoundations.Exec
variable {I : Interface} {A E : Type} {L R : Sem I}

/--
A single finite observation. For example, an event can precede a gap. Use the
waiting case to mark an exhausted observation budget.
-/
inductive Trace (E A : Type) where
  /-- The finite observation budget expired. -/
  | waiting
  /-- Execution stopped at a gap with the given reason. -/
  | gap (why : String)
  /-- The computation returned a value. -/
  | done (a : A)
  /-- The computation yielded with an optional event, then showed the tail. -/
  | more (event : Option E) (tail : Trace E A)
  deriving Repr, DecidableEq

/--
At depth zero only waiting is possible. At positive depth, waiting is
impossible. The interpreter must admit the matching outcome for a gap or
return. For a yield, it must admit the given optional event and some residual
that shows the tail at depth one less.
-/
def Shows (L : Sem I) : (n : Nat) → Cut I E A n → Trace E A → Prop
  | 0, _, t => t = .waiting
  | _+1, _, .waiting => False
  | _+1, p, .gap why => L.ok p (.gap why)
  | _+1, p, .done a => L.ok p (.value (.inl a))
  | n+1, p, .more e t => ∃ k, L.ok p (.value (.inr (e,k))) ∧ Shows L n k t

/--
If the left cut simulates into the right cut at the given depth, every trace
shown by the left cut is shown by the right cut at that depth. Induct on depth.
Use the matched interpreter outcome at positive depth, then recurse on the
matched residual for a yield.
-/
theorem witness (n : Nat) {p q : Cut I E A n} (h : Sim L R n p q)
    (t : Trace E A) (obs : Shows L n p t) : Shows R n q t := by
  induction n generalizing t with
  | zero => exact obs
  | succ n ih =>
    cases t with
    | waiting => exact obs
    | gap s =>
      obtain ⟨_,ok,matchEnd⟩ := h _ obs
      cases matchEnd
      exact ok
    | done a =>
      obtain ⟨_,ok,matchEnd⟩ := h _ obs
      cases matchEnd with
      | val pair => cases pair; exact ok
    | more e t =>
      obtain ⟨s,hs,st⟩ := obs
      obtain ⟨_,ok,matchEnd⟩ := h _ hs
      cases matchEnd with
      | val pair =>
        cases pair with
        | next _ sub => exact ⟨_,ok,ih sub t st⟩

/--
The interpreter shows the given trace at the given cut depth. For example, a
budget can distinguish a return before a yield from a return after it.
-/
def timed (L : Sem I) (p : Res I E A) (x : Nat × Trace E A) :=
  Shows L x.1 (p.cut x.1) x.2

/--
Collect emitted events in order and the final outcome, if present. A return
or gap gives a terminal outcome. Silence adds no event, and waiting gives
no terminal outcome. Use the original trace when yield positions matter.
-/
def visible : Trace E A → List E × Option (End A)
  | .waiting => ([],none)
  | .gap why => ([],some (.gap why))
  | .done a => ([],some (.value a))
  | .more e t => (e.toList ++ (visible t).1,(visible t).2)

/--
The projected test holds when there exists one source test that holds and
satisfies the projection predicate for the target test. For example, project
a timed trace to its visible events. This permits combining details of one
witness in the same test.
-/
def project {P X Y : Type} (v : P → X → Prop) (test : X → Y → Prop)
    (p : P) (y : Y) := ∃ x, v p x ∧ test x y

/--
If the first program refines the second in the original view, it also refines
it after applying any projection predicate. Reuse the same source test for
the projected observation.
-/
theorem weaken {P X Y : Type} {v : P → X → Prop} {p q : P}
    (h : Ref v p q) (test : X → Y → Prop) : Ref (project v test) p q := by
  rintro y ⟨x,yes,e⟩
  exact ⟨x,h x yes,e⟩

/--
If the first resumption simulates the second at every depth, any projected
test that holds for the first under the left interpreter holds for the
second under the right. Keep the same timed trace and apply {name}`witness`.
-/
theorem observe {p q : Res I E A} (h : Strong L R p q) {Y : Type}
    (test : Nat × Trace E A → Y → Prop) (y : Y) :
    project (timed L) test p y → project (timed R) test q y := by
  rintro ⟨⟨n,t⟩,yes,e⟩
  exact ⟨(n,t),witness n (h n) t yes,e⟩

/--
A terminal outcome is possible if some finite cut shows a trace with that
outcome. For example, an emitted event followed by a gap witnesses the gap.
Use {name}`timed` when the test also needs the event or depth.
-/
def ends (L : Sem I) (p : Res I E A) : End A → Prop :=
  project (timed L) (fun x z => (visible x.2).2 = some z) p

/--
The list of events is possible if it is a prefix of the visible events of
some timed trace. For example, a one-event list can be admitted along a
trace that later gaps. Use {name}`timed` when a test needs the final result.
-/
def emits (L : Sem I) (p : Res I E A) : List E → Prop :=
  project (timed L) (fun x xs => xs <+: (visible x.2).1) p

/--
If the first resumption simulates the second at every depth, each terminal
outcome possible on the left is possible on the right. Use {name}`observe`
with the terminal projection.
-/
theorem preserves_ends {p q : Res I E A} (h : Strong L R p q) :
    ∀ x, ends L p x → ends R q x := observe h _

/--
If the first resumption simulates the second at every depth, each visible
output prefix possible on the left is possible on the right. Use
{name}`observe` with the output-prefix projection.
-/
theorem preserves_outputs {p q : Res I E A} (h : Strong L R p q) :
    ∀ xs, emits L p xs → emits R q xs := observe h _

end BelayFoundations.Obs
