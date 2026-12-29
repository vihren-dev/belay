import BelayFoundations.Math.Summary
import BelayFoundations.Core

set_option doc.verso true

/-! An observation is an ordinary function. A rule is an executable witness
that one observation carries enough information to answer another. -/
namespace Belay.Relational.Observation
open BelayFoundations Exec
variable {S T A B C : Type}

/-- An executable decoder with a correctness equation. For example, a row count determines whether a
result is empty. Use identity when no conversion is needed. -/
structure Rule (summary : S → A) (target : S → B) where
  /-- Produce the target from any summary. Choose a default on unreachable inputs if necessary. -/
  decode : A → B
  /-- For every source, decoding its summary gives its target. No equation constrains summaries
  outside the image. -/
  sound : ∀ s, decode (summary s) = target s

namespace Rule
variable {a : S → A} {b : S → B} {c : S → C}

/-- Use a summary unchanged as its own target, for example to start a chain of count observations. -/
def identity (f : S → A) : Rule f f := ⟨id, fun _ => rfl⟩

/-- Decode through an intermediate summary. For example compute a clipped count before testing
emptiness. -/
def chain (r : Rule a b) (t : Rule b c) : Rule a c :=
  ⟨t.decode ∘ r.decode, fun s => by simp [r.sound, t.sound]⟩

/-- Restrict a decoder to inputs produced by a function. Use identity to keep the original input
domain. -/
def along (r : Rule a b) (f : T → S) : Rule (a ∘ f) (b ∘ f) :=
  ⟨r.decode, fun t => r.sound (f t)⟩

/-- Supply both answers from one summary, such as a count and an emptiness test. -/
def pair (r : Rule a b) (t : Rule a c) : Rule a (fun s => (b s,c s)) :=
  ⟨fun x => (r.decode x,t.decode x), fun s => by simp [r.sound,t.sound]⟩

/-- Transport a decoder to a pointwise equal target. The executing function stays the same. -/
def cast {c' : S → B} (r : Rule a b) (h : ∀ s, b s = c' s) : Rule a c' :=
  ⟨r.decode, fun s => (r.sound s).trans (h s)⟩

/-- Restrict the decoder to summaries with evidence of a source. The evidence cannot reveal the source
at runtime. -/
def onImage (r : Rule a b) : Rule (Summary.encode a) b :=
  ⟨fun x => r.decode x.val, r.sound⟩

/-- Apply a decoder after a successful program. An earlier gap retains its reason. -/
def read {I : Interface} (r : Rule a b) (source : Program I A) : Program I B :=
  source.bind fun x => .ret (r.decode x)

/-! For example, {assert}`(identity Nat.succ).decode 7 = 7`. -/

end Rule
end Belay.Relational.Observation
