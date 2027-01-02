import BelayFoundations.Observation

set_option doc.verso true

/-! Check that {name}`BelayFoundations.Obs.timed` can miss the point of
commitment that {name}`BelayFoundations.Obs.Strong` distinguishes. Then use
{name}`BelayFoundations.Obs.lift` to show that even mutual simulation in a
fixed world can miss a change to the requested evidence. -/
namespace FoundationTests.Boundaries
open BelayFoundations Resumption Exec Obs
/-- Each slot names a bit in a fixed world. -/
abbrev I : Interface := ⟨Nat, fun _ => Bool⟩
/-- A run can suspend before returning a bit. -/
abbrev Proc := Res I Unit Bool

/-- All Boolean replies are permitted at each request. -/
def choices : (q : I.Q) → Spec I (I.A q) := fun _ => Spec.choose (fun _ => True)

/-- Each call may choose either Boolean, independently of preceding calls. -/
def hidden := contract choices (fun _ => false)

/-- An opaque request permits an end exactly when some Boolean reply leads to it. Expand {name}`Spec.choose_bind`. -/
theorem ask {A : Type} (i : Nat) (k : Bool → Program I A) (o : End A) :
    hidden.ok (.ask i k) o ↔ ∃ b, hidden.ok (k b) o := by
  change Spec.bind (Spec.choose (fun _ : Bool => True)) (fun b =>
    Completion.denote (I := I) choices (k b)) (fun _ => false) o ↔ _
  rw [Spec.choose_bind]
  simp [hidden,contract]

/-- A return permits only its own value, by the return law. -/
theorem ret {A : Type} (a : A) (o : End A) :
    hidden.ok (.ret a) o ↔ .value a = o := hidden.ret _ _

/-- A read of slot zero. -/
def read : Program I Bool := .ask 0 .ret

/-- Decide before a voluntary suspension. -/
def early : Proc := do
  let b ← Res.lift read
  Res.pause none (pure b)

/-- Decide after the same visible suspension. -/
def late : Proc := Res.pause none (Res.lift read)

/-- Each positive cut of the early decision asks before its pause. -/
theorem before (n : Nat) : early.cut (n+1) = Program.ask (I := I) 0 (fun b =>
    .ret (.inr (none,(Res.now (I := I) (E := Unit) b).cut n))) := rfl

/-- Each positive cut of the late decision pauses before its request. -/
theorem after (n : Nat) : late.cut (n+1) = Program.ret (I := I)
    (.inr (none,(Res.lift (E := Unit) read).cut n)) := rfl

/-- At every depth a hidden read shows exactly the traces of some fixed bit. Split on the budget and expand the first request. -/
theorem coin (n : Nat) (t : Trace Unit Bool) :
    Shows hidden n ((Res.lift read).cut n) t ↔
      ∃ b, Shows hidden n ((Res.now b).cut n) t := by
  cases n with
  | zero => simp [Shows]
  | succ n =>
    have head : (Res.lift (E := Unit) read).cut (n+1) =
        Program.ask (I := I) 0 (fun b => (Res.now (I := I) (E := Unit) b).cut (n+1)) := rfl
    rw [head]
    cases t <;> simp [Shows,ask,Res.now,ret]

/-- At every budget the linear timed observations coincide. Split on the first yield and use {name}`coin` for the remaining trace. -/
theorem linear : Same (timed hidden) early late := by
  funext x
  apply propext
  rcases x with ⟨n,t⟩
  change Shows hidden n (early.cut n) t ↔ Shows hidden n (late.cut n) t
  cases n with
  | zero => rfl
  | succ n =>
    rw [before,after]
    cases t with
    | more e t =>
      cases e <;> simp [Shows,ask,ret,coin,Bool.exists_bool,or_and_right,exists_or]
    | _ => simp [Shows,ask,ret]

/-- For each bit, {name}`Sim` under {name}`hidden` on both sides fails
from the depth-one cut of {name}`Res.lift` of {name}`read` to the
depth-one cut of {name}`Res.now` of that bit. The read can return
the opposite bit, which the fixed branch cannot match. -/
theorem neither (b : Bool) :
    ¬ Sim hidden hidden 1 ((Res.lift (E := Unit) read).cut 1)
      ((Res.now b).cut 1) := by
  intro h
  have yes : Shows hidden 1 ((Res.lift (E := Unit) read).cut 1) (.done (!b)) :=
    (coin 1 _).mpr ⟨!b,(hidden.ret _ _).mpr rfl⟩
  have no := witness 1 h _ yes
  cases b <;> simp [Shows,Res.now,ret] at no

/-- The late choice cannot simulate into the early choice. After the first yield, use {name}`neither` to rule out either fixed branch. -/
theorem branching : ¬ Strong hidden hidden late early := by
  intro h
  have sub := h 2
  rw [after 1,before 1] at sub
  obtain ⟨y,hy,m⟩ := sub _ ((hidden.ret _ _).mpr rfl)
  obtain ⟨b,hb⟩ := (ask _ _ _).mp hy
  obtain rfl := (ret _ _).mp hb
  cases m with
  | val pair => cases pair with
    | next _ hstep => exact neither b hstep

/-- The same slot is read twice, without an intervening yield. -/
def repeatRead : Program I Bool :=
  .ask 0 fun a => .ask 0 fun b => .ret (a == b)

/-- For every fixed world, both reads and a constant true result simulate each other. Use stability of the slot to prove equality on every run. -/
theorem cached (w : World I) :
    Strong (direct w) (direct w) (Res.lift (E := Unit) repeatRead) (Res.now true) ∧
    Strong (direct w) (direct w) (Res.now (E := Unit) true) (Res.lift repeatRead) := by
  have eq : run w repeatRead = End.value true := by
    change End.value (w 0 == w 0) = End.value true
    simp
  change Strong _ _ (Res.lift repeatRead) (Res.lift (Program.ret true)) ∧
    Strong _ _ (Res.lift (Program.ret true)) (Res.lift repeatRead)
  constructor
  · apply Obs.lift
    intro x h
    change run w repeatRead = x at h
    rw [eq] at h
    subst x
    exact ⟨_,rfl,.val rfl⟩
  · apply Obs.lift
    intro x h
    change End.value true = x at h
    subst x
    exact ⟨_,eq,.val rfl⟩

/-- With fresh replies, a false trace is possible only for the two reads. Choose opposite replies. -/
theorem fresh :
    timed hidden (Res.lift (E := Unit) repeatRead) (1,.done false) ∧
    ¬ timed hidden (Res.now (I := I) (E := Unit) true) (1,.done false) := by
  constructor
  · change hidden.ok (.ask 0 fun a => .ask 0 fun b =>
      .ret (Sum.inl (a == b) : Bool ⊕ Option Unit × Cut I Unit Bool 0)) (.value (.inl false))
    exact (ask _ _ _).mpr ⟨false,(ask _ _ _).mpr ⟨true,(ret _ _).mpr rfl⟩⟩
  · simp [timed,Shows,Res.now,ret]

/-- A direct demand log records read addresses, even if a result is discarded. -/
def reads {A : Type} (w : World I) : Program I A → List Nat
  | .ret _ | .gap _ => []
  | .ask i k => i :: reads w (k (w i))

/-- In every fixed world the two programs satisfy {name}`Strong` in both
directions, yet their demand logs differ. Combine {name}`cached` with
the two reads of slot zero versus the empty log. -/
theorem demand (w : World I) :
    Strong (direct w) (direct w) (Res.lift (E := Unit) repeatRead) (Res.now true) ∧
    Strong (direct w) (direct w) (Res.now (E := Unit) true) (Res.lift repeatRead) ∧
    reads w repeatRead ≠ reads w (Program.ret true) :=
  ⟨(cached w).1, (cached w).2, by simp [repeatRead, reads]⟩

end FoundationTests.Boundaries
