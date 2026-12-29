import BelayRelational.Observation
import BelayFoundations.Claim
import BelayFoundations.Collection.Request

set_option doc.verso true

/-! Composition and replacement at the pure and execution boundaries. -/
namespace Belay.Relational.Observation
open BelayFoundations Exec
variable {S A B C E : Type} {I : Interface}
variable {a : S → A} {b : S → B} {c : S → C}

/-- For any rule, sources with equal summaries have equal targets. Proof sketch. Rewrite both targets
with the correctness equation and substitute equality of summaries. -/
theorem Rule.enough (r : Rule a b) : Summary.Enough a b := by
  intro s t h
  rw [← r.sound, ← r.sound t, h]

/-- A rule on the reachable image exists exactly when every two equal summaries have equal targets. This does not construct an executable decoder from the proposition. Proof sketch. Use {name}`Summary.factor` and package or unpack the rule. -/
theorem image_iff : Nonempty (Rule (Summary.encode a) b) ↔ Summary.Enough a b := by
  rw [Summary.factor]
  exact ⟨fun ⟨r⟩ => ⟨r.decode,r.sound⟩, fun ⟨f,h⟩ => ⟨⟨f,h⟩⟩⟩

/-- Given two rules for the same summary and target, their decoders agree at every reachable summary.
Unreachable inputs are unrestricted. Proof sketch. Choose a source witness and rewrite both answers to
its target. -/
theorem Rule.unique (r t : Rule a b) (x : Summary.Image a) :
    r.decode x.val = t.decode x.val := by
  obtain ⟨x,s,rfl⟩ := x
  exact (r.sound s).trans (t.sound s).symm

/-- A decoder producing a pair exists exactly when a decoder for each component exists on the same
summary domain. Proof sketch. Project the pair in one direction and combine the two rules in the
other. -/
theorem pair_iff :
    Nonempty (Rule a (fun s => (b s,c s))) ↔ Nonempty (Rule a b) ∧ Nonempty (Rule a c) := by
  constructor
  · rintro ⟨r⟩
    exact ⟨⟨⟨Prod.fst ∘ r.decode, fun s => congrArg Prod.fst (r.sound s)⟩⟩,
      ⟨⟨Prod.snd ∘ r.decode, fun s => congrArg Prod.snd (r.sound s)⟩⟩⟩
  · rintro ⟨⟨r⟩,⟨t⟩⟩
    exact ⟨r.pair t⟩

/-- For a fixed observation, continuation and contract, agreement of observed programs implies
agreement after continuation for every program pair precisely when the observation determines the
continuation result in each allowed world. No worlds makes both sides vacuous. Proof sketch. Test the
implication on constant returns. Conversely, split both runs into returns and gaps, preserving the gap
reason. -/
theorem context_iff (see : A → B) (k : A → Program I C) (ok : World I → Prop) :
    (∀ p q : Program I A,
      (∀ w, ok w → run w (p.bind fun x => .ret (see x)) =
        run w (q.bind fun x => .ret (see x))) →
      ∀ w, ok w → run w (p.bind k) = run w (q.bind k)) ↔
      ∀ w, ok w → Summary.Enough see (fun x => run w (k x)) := by
  constructor
  · intro h w hw x y e
    exact h (.ret x) (.ret y) (fun _ _ => congrArg End.value e) w hw
  · intro h p q same w hw
    have e := same w hw
    rw [run_bind, run_bind] at e ⊢
    cases hp : run w p <;> cases hq : run w q <;> simp [hp,hq,run_ret] at e
    · exact h w hw _ _ e
    · rw [e]

/-- For every producer and world, executing a composed decoder agrees with executing both decoders in
sequence, even on unreachable summaries or gaps. Proof sketch. Split the producer result after
expanding both binds. -/
theorem Rule.run_chain (r : Rule a b) (t : Rule b c) (src : Program I A) (w : World I) :
    run w ((r.chain t).read src) = run w (t.read (r.read src)) := by
  simp only [read, run_bind]
  cases run w src <;> rfl

/-- If a program yields the summary of a given source in a world, reading the rule yields its target
in that world. Proof sketch. Substitute the producer result and use decoder soundness. -/
theorem Rule.run_read (r : Rule a b) (src : Program I A) (w : World I) (s : S)
    (h : run w src = .value (a s)) : run w (r.read src) = .value (b s) := by
  rw [read, run_bind, h, ← r.sound s]
  rfl

/-- If a producer ends in a gap, reading any rule preserves the gap and its reason in that world.
Proof sketch. The gap case of bind skips the decoder. -/
theorem Rule.run_gap (r : Rule a b) (src : Program I A) (w : World I) (g : String)
    (h : run w src = .gap g) : run w (r.read src) = .gap g := by
  rw [read, run_bind, h]

/-- If a program coherently supplies the summary of the indexed state under a contract, reading the
rule coherently supplies the target for each admissible world. Proof sketch. Apply the successful read
equation at each such world. -/
theorem Rule.coherent (r : Rule a b) {contract : Contract (World I) E}
    (state : World I → S) {src : Program I A}
    (h : Deferred.Coherent contract (a ∘ state) src) :
    Deferred.Coherent contract (b ∘ state) (r.read src) :=
  fun w hw => r.run_read src w (state w) (h w hw)

/-- If two continuations agree for every reached return value in every allowed world, binding either
one to the producer gives the same end in those worlds. Unreached values are unconstrained. Proof
sketch. Split on the producer. A gap bypasses both continuations. -/
theorem bind_congr (ok : World I → Prop) (src : Program I A)
    (f g : A → Program I B)
    (h : ∀ w, ok w → ∀ x, run w src = .value x → run w (f x) = run w (g x)) :
    ∀ w, ok w → run w (src.bind f) = run w (src.bind g) := by
  intro w hw
  rw [run_bind, run_bind]
  cases e : run w src with
  | gap => rfl
  | value x => exact h w hw x e

/-- If the producer returns the given summary, binding a continuation after decoding has the same end
as applying that continuation directly to the target in that world. Proof sketch. Substitute the
successful read into the bind equation. -/
theorem Rule.continueWith (r : Rule a b) (src : Program I A)
    (k : B → Program I C) (w : World I) (s : S) (h : run w src = .value (a s)) :
    run w ((r.read src).bind k) = run w (k (b s)) := by
  rw [run_bind, r.run_read src w s h]

/-- If two programs agree in each admissible world, every end, including any gap, is possible for one
exactly when possible for the other. An empty contract admits no end. Proof sketch. Reuse the same
witnessing world and rewrite the run in each direction. -/
theorem transfer (ok : World I → Prop) (p q : Program I A)
    (h : ∀ w, ok w → run w p = run w q) (o : End A) :
    Outcomes ok p o ↔ Outcomes ok q o := by
  constructor
  · rintro ⟨w,hw,e⟩
    exact ⟨w,hw,(h w hw).symm.trans e⟩
  · rintro ⟨w,hw,e⟩
    exact ⟨w,hw,(h w hw).trans e⟩

end Belay.Relational.Observation
