import BelayFoundations.Observation.Tests
import BelayFoundations.Completion
import BelayFoundations.Resumption

/-!
Forward simulation matches whole segments. At each yield it selects a
matching residual, then checks future moves against that residual.
-/
set_option doc.verso true

namespace BelayFoundations.Obs
open Resumption BelayFoundations.Exec
variable {I J : Interface} {A B C D E : Type}

/--
An interpreter for finite programs over one interface. The fields state how
its outcome predicate treats pure returns and sequencing. Use the direct
interpreter when every question has a fixed answer.
-/
structure Sem (I : Interface) where
  /-- All outcomes admitted by this interpreter for the given segment. -/
  ok : {X : Type} → Program I X → End X → Prop
  /-- For every value and candidate outcome, a pure return admits the outcome
  exactly when the outcome is that value. -/
  ret : ∀ {X : Type} (x : X) o, ok (.ret x) o ↔ .value x = o
  /-- For every initial program, continuation, and candidate outcome, sequencing
  admits the outcome exactly when the initial program has an admitted outcome
  that is either the same gap or a value whose continuation admits the candidate. -/
  bind : ∀ {X Y : Type} (p : Program I X) (k : X → Program I Y) o,
    ok (p.bind k) o ↔ ∃ z, ok p z ∧ match z with
      | .gap s => End.gap s = o
      | .value a => ok (k a) o

/--
Interpret a segment by equality to {name}`Exec.run` in the given world. For
example, a pure return has just its value as an outcome. Use this interpreter
when the world resolves every question.
-/
def direct (w : World I) : Sem I where
  ok p o := run w p = o
  ret _ _ := Iff.rfl
  bind p k o := by
    simp only [run_bind, exists_eq_left']
    cases run w p <;> simp

/--
Interpret a segment by {name}`Completion.denote` using one contract and one
world. For example, a contract can admit two replies to one question in that
world. Use {name}`direct` when the world already fixes every reply.
-/
def contract (r : (q : I.Q) → Spec J (I.A q)) (u : World J) : Sem I where
  ok p o := Completion.denote r p u o
  ret _ _ := Iff.rfl
  bind p k o := by rw [Completion.denote_bind]; rfl

/--
Two outcomes match if they are gaps with the same reason or values related by
the supplied relation. A gap and a value cannot match. Use equality when the
values must agree exactly.
-/
inductive Matched (R : A → B → Prop) : End A → End B → Prop
  /-- A gap matches the same gap reason. -/
  | gap (s : String) : Matched R (.gap s) (.gap s)
  /-- Related values match. -/
  | val {a b} : R a b → Matched R (.value a) (.value b)

variable {L R K : Sem I}

/--
For every outcome the left interpreter admits for the left program, the right
interpreter admits some outcome for the right program that matches it under
{name}`Matched`. Use equality of values for a replacement at the same result
type. There is no demand on the right when the left admits no outcome.
-/
def Supports (L R : Sem I) (rel : A → B → Prop) (p : Program I A) (q : Program I B) :=
  ∀ x, L.ok p x → ∃ y, R.ok q y ∧ Matched rel x y

/--
If the two returned values are related, the pure return programs satisfy
{name}`Supports` for those interpreters and that relation. The return laws
force the left outcome and admit its matching outcome on the right.
-/
theorem returns {a : A} {b : B} {rel : A → B → Prop} (h : rel a b) :
    Supports L R rel (.ret a) (.ret b) := by
  intro o ho
  obtain rfl := (L.ret a o).mp ho
  exact ⟨_,(R.ret _ _).mpr rfl,.val h⟩

/--
Assume the initial programs satisfy {name}`Supports` for the input relation,
and each pair of related values selects continuations that satisfy
{name}`Supports` for the output relation. The bound programs then satisfy
the output relation. A gap in the initial program passes through unchanged.

Use the interpreter's sequencing law to extract the first outcome. Match
that outcome before invoking the continuation hypothesis for a value.
-/
theorem follow {p : Program I A} {q : Program I B} {rel : A → B → Prop}
    {out : C → D → Prop} {f : A → Program I C} {g : B → Program I D}
    (h : Supports L R rel p q) (hk : ∀ a b, rel a b → Supports L R out (f a) (g b)) :
    Supports L R out (p.bind f) (q.bind g) := by
  intro x hx
  obtain ⟨z,hz,hx⟩ := (L.bind _ _ _).mp hx
  obtain ⟨v,hv,m⟩ := h z hz
  cases m with
  | gap s =>
    change End.gap s = x at hx
    subst x
    exact ⟨_,(R.bind _ _ _).mpr ⟨_,hv,rfl⟩,.gap _⟩
  | val h' =>
    obtain ⟨y,hy,eq⟩ := hk _ _ h' x hx
    exact ⟨y,(R.bind _ _ _).mpr ⟨_,hv,hy⟩,eq⟩

/--
Relate two replies from a resumption segment. Two returns must have the same
value. Two yields must have the same event, or both be silent, and their
residuals must satisfy the given relation. A return cannot match a yield.
-/
inductive Layer (E A : Type) (rel : B → C → Prop) :
    A ⊕ (Option E × B) → A ⊕ (Option E × C) → Prop
  /-- A return matches the same value. -/
  | done (a : A) : Layer E A rel (.inl a) (.inl a)
  /-- A yield matches the same optional event and a related residual. -/
  | next (e : Option E) {s t} : rel s t → Layer E A rel (.inr (e,s)) (.inr (e,t))

/--
At depth zero any pair of cuts is related. At positive depth every admitted
left segment outcome must have a matching right outcome. Gaps must agree
in reason. Returns and yields match according to {name}`Layer`, using
simulation at one less depth for the two residuals. Use depth zero when no
segment can be observed.
-/
def Sim (L R : Sem I) {E A : Type} :
    (n : Nat) → Cut I E A n → Cut I E A n → Prop
  | 0, _, _ => True
  | n+1, p, q => Supports L R (Layer E A (Sim L R n)) p q

/--
For every finite depth, the two resumption cuts satisfy {name}`Sim`.
Depth zero imposes no condition. The formula imposes no separate matching
condition on infinite paths.
-/
def Strong (L R : Sem I) (p q : Res I E A) :=
  ∀ n, Sim L R n (p.cut n) (q.cut n)

/--
For each depth and cut, a cut simulates itself under one interpreter. Match
each outcome with itself and apply induction on depth to matched residuals.
-/
theorem identity (L : Sem I) (n : Nat) (p : Cut I E A n) : Sim L L n p p := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro x h
    refine ⟨x,h,?_⟩
    rcases x with (a|⟨e,t⟩)|s
    · exact .val (.done _)
    · exact .val (.next e (ih t))
    · exact .gap _

/--
At the same depth, simulation from the first cut to the second and from the
second to the third gives simulation from the first to the third. Match each
first outcome through its middle witness, then compose residual matches by
induction on depth.
-/
theorem compose (n : Nat) {p q t : Cut I E A n}
    (pq : Sim L R n p q) (qt : Sim R K n q t) : Sim L K n p t := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro x h
    obtain ⟨y,hy,f⟩ := pq x h
    obtain ⟨z,hz,g⟩ := qt y hy
    refine ⟨z,hz,?_⟩
    cases f with
    | gap => cases g; exact .gap _
    | val f =>
      cases g with
      | val g =>
        apply Matched.val
        cases f with
        | done => cases g; exact .done _
        | next e hstep => cases g with | next _ k => exact .next e (ih hstep k)

/--
If every outcome of every finite program under the left interpreter is also
admitted by the right, each resumption simulates itself across the
interpreters. Reuse each left outcome on the right and apply induction on
depth after a yield.
-/
theorem interpret (L R : Sem I)
    (sub : ∀ {X : Type} (p : Program I X) x, L.ok p x → R.ok p x)
    (p : Res I E A) : Strong L R p p := by
  have aux (n : Nat) (c : Cut I E A n) : Sim L R n c c := by
    induction n with
    | zero => trivial
    | succ n ih =>
      intro x hx
      refine ⟨x,sub _ _ hx,?_⟩
      rcases x with (a|⟨e,t⟩)|s
      · exact .val (.done _)
      · exact .val (.next e (ih t))
      · exact .gap _
  exact fun n => aux n _

/--
If the contract in its world admits the direct world's answer to every
question, then every resumption under {name}`direct` simulates that same
resumption under {name}`contract`. Use {name}`run_allowed` for
outcome inclusion in each finite program.
Apply {name}`interpret` to lift inclusion to all finite depths.
-/
theorem implement (w : World I) (r : (q : I.Q) → Spec J (I.A q)) (u : World J)
    (law : ∀ q, r q u (.value (w q))) (p : Res I E A) :
    Strong (direct w) (contract r u) p p := by
  apply interpret
  intro X f x h
  change run w f = x at h
  subst x
  exact run_allowed w u r law f

end BelayFoundations.Obs
