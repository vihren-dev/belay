module

public import Belay.Core.Effects.RequestReplay

public section

set_option doc.verso true

/-! Complete evidence for a fixed concrete run reproduces its answer,
database effects and stops. A consumed entry is never restored on rollback. -/

namespace Belay.Core.Effects.Decoder

variable {K : Type → Type 1} {S F G X Y E : Type} {Scope : Type → Type → Type 1}
  {m : RequestSemantics K} {e : Inputs m G}

/-- For every typed question, including ones the program never asks,
some entry decodes to the engine policy's answer for an engine choice
or to the fixed input for an environmental reading. All external inputs
must therefore be available for this sufficient condition. -/
@[expose] def Complete (d : Decoder e E) (pick : Policy m) : Prop :=
  ∀ {A} (q : Request K A), ∃ entry x, d.decode q entry = some x ∧
    (if h : m.origin q.kind = .engine then some (pick q h).val
     else (e.read q).map Subtype.val) = some x

/-- At each starting state there is a log that reproduces the concrete
result and leaves any appended suffix untouched. -/
@[expose] def Reproduces (run : Machine Id S F G X) (again : Machine (Replay E) S F G X) : Prop :=
  ∀ s, ∃ log : Tape E, ∀ tail, again s (log ++ tail) = .ok (run s, tail)

/-- A reproducible computation followed by a reproducible continuation
is reproducible. Proof sketch: append the two logs on normal return. A
failure, divergence or gap needs just the first log. -/
theorem Reproduces.bind {a : Machine Id S F G X} {b : Machine (Replay E) S F G X}
    {f : X → Machine Id S F G Y} {g : X → Machine (Replay E) S F G Y}
    (h : Reproduces a b) (next : ∀ x, Reproduces (f x) (g x)) :
    Reproduces (a >>= f) (b >>= g) := by
  intro s
  obtain ⟨log, first⟩ := h s
  change ∃ items : Tape E, ∀ tail,
    (b s (items ++ tail) >>= fun pair => Machine.resume g pair.1 pair.2) =
      .ok (Machine.resume f (a s), tail)
  cases eq : a s with
  | ret result t =>
    cases result with
    | ok x =>
      obtain ⟨more, last⟩ := next x t
      refine ⟨log ++ more, fun tail => ?_⟩
      rw [List.append_assoc, first, eq]
      exact last tail
    | error =>
      refine ⟨log, fun tail => ?_⟩
      rw [first, eq]
      rfl
  | unsupported | diverged =>
    refine ⟨log, fun tail => ?_⟩
    rw [first, eq]
    rfl

/-- Complete evidence reproduces each individual question, including
its original state. Proof sketch: reserve one matching entry and split
on the origin to recover the concrete answer. -/
theorem Complete.reproduces {d : Decoder e E} {pick : Policy m}
    (h : d.Complete pick) (q : Request K X) :
    Reproduces (S := S) (F := F) (e.choose pick q) (d.replay q) := by
  intro s
  obtain ⟨entry, x, decoded, value⟩ := h q
  refine ⟨[(q.id, entry)], fun tail => ?_⟩
  simp only [replay, List.cons_append, List.nil_append, ite_eq_left, decoded, Inputs.choose]
  split at value
  · simp_all
  · rename_i external
    cases hx : e.read q with
    | none => simp [hx] at value
    | some y =>
      simp [hx] at value
      subst x
      simp [external, Inputs.external, hx]

/-- For complete decoders and scope handlers that preserve reproduction,
each concrete program run has exact replay evidence for its whole result.
Proof sketch: simulate the folds with the log-extension property. Specialize
the resulting replay to an empty suffix so that the final check succeeds. -/
theorem Complete.reproduce {d : Decoder e E} {pick : Policy m}
    (h : d.Complete pick)
    (run : Scopes Scope (Machine Id S F G)) (again : Scopes Scope (Machine (Replay E) S F G))
    (law : ∀ {A B} (tag : Scope A B) {a b},
      Reproduces a b → Reproduces (run tag a) (again tag b))
    (p : Program (Operations K S F G) Scope X) (s : S) :
    ∃ log, finish (p.fold (d.handler again)) s log = .ok (p.fold (e.concrete pick run) s) := by
  have proof : Reproduces (p.fold (e.concrete pick run)) (p.fold (d.handler again)) := by
    refine Simulation.fold (l := e.concrete pick run) (r := d.handler again)
      (rel := fun a b => Reproduces a b)
      { ret := fun _ _ => ⟨[], fun _ => rfl⟩, call := ?_, scope := law, bind := Reproduces.bind } p
    intro A op
    cases op with
    | left q => exact h.reproduces q
    | right op =>
      intro state
      refine ⟨[], fun _ => ?_⟩
      cases op <;> rfl
  obtain ⟨log, eq⟩ := proof s
  specialize eq []
  rw [List.append_nil] at eq
  refine ⟨log, ?_⟩
  unfold finish
  rw [eq]
  rfl

end Belay.Core.Effects.Decoder
