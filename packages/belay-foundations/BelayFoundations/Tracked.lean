import BelayFoundations.Deferred
import BelayFoundations.Core

set_option doc.verso true

namespace BelayFoundations
open Exec
variable {I : Interface} {A B : Type}

/-- For every listed question the two worlds return the same answer.
Unlisted questions are unrestricted. -/
def Agree (w v : World I) (qs : List I.Q) :=
  ∀ q ∈ qs, w q = v q

/-- Matching the old reads must reproduce both the result and the new read list. -/
structure Tracked (I : Interface) (A : Type) where
  /-- Value and dependency list. Dynamic reads retain their order and repetitions. -/
  run : Deferred (World I) (A × List I.Q)
  /-- For any old and new world, agreement on the old reads gives the same value and reads. -/
  stable : ∀ w v, Agree w v (run.eval w).2 → run.eval w = run.eval v

namespace Tracked

/-- A constant needs no reads. -/
def constant (a : A) : Tracked I A :=
  ⟨.known (a, []), fun _ _ _ => rfl⟩

/-- Read and record one question, even when its answer repeats a previous one. -/
def read (q : I.Q) : Tracked I (I.A q) :=
  ⟨.pending (fun w => (w q, [q])), by
    intro w v h
    exact Prod.ext (h q (by simp)) rfl⟩

/-- Run only the continuation selected by the first value. -/
def andThen (a : Tracked I A) (k : A → Tracked I B) : Tracked I B where
  run := a.run.bind fun r => (k r.1).run.map fun s => (s.1, r.2 ++ s.2)
  stable := by
    intro w v h
    simp only [Deferred.eval_bind, Deferred.eval_map] at h ⊢
    have e := a.stable w v (fun q hq => h q (List.mem_append_left _ hq))
    have f := (k (a.run.eval w).1).stable w v
      (fun q hq => h q (List.mem_append_right _ hq))
    rw [← e, f]

/-- Ordinary do notation threads the read lists. -/
instance : Monad (Tracked I) where
  pure := constant
  bind := andThen

/-- A whole-function dependency bound can be supplied with a proof. -/
def bounded (f : World I → A) (qs : List I.Q)
    (h : ∀ w v, Agree w v qs → f w = f v) : Tracked I A :=
  ⟨.pending (fun w => (f w, qs)), fun w v e => Prod.ext (h w v e) rfl⟩

/-- A comparison can decline to establish equality for any question.
Use {name}`Bool.false` for answer types without a comparison. -/
structure Comparison (I : Interface) where
  /-- Confirm equality or decline the cache hit. -/
  same : (q : I.Q) → I.A q → I.A q → Bool
  /-- Every successful comparison must give equal answers. Failure imposes no condition. -/
  sound : ∀ q a b, same q a b → a = b

/-- Compare every type of answer by decidable equality when available. -/
def exactComparison [∀ q, DecidableEq (I.A q)] : Comparison I :=
  ⟨fun _ a b => decide (a = b), fun _ _ _ h => of_decide_eq_true h⟩

/-- A cache belongs to one computation, including its captured arguments, and one
admissibility predicate. Use the constantly true predicate for unconditional runs. -/
structure Cache (a : Tracked I A) (valid : World I → Prop) where
  /-- Original assignment. -/
  world : World I
  /-- The assumptions hold at the original assignment. -/
  admitted : valid world
  /-- Recorded answer and dependencies. -/
  result : A × List I.Q
  /-- Running the specified computation at this assignment yields exactly the stored pair. -/
  exactRun : a.run.eval world = result

variable {a : Tracked I A} {valid : World I → Prop}

/-- Save a fresh evaluation. Use this whenever parameters or assumptions change. -/
def save (a : Tracked I A) (valid : World I → Prop) (w : World I) (hw : valid w) :
    Cache a valid := ⟨w, hw, a.run.eval w, rfl⟩

/-- Require the new assignment to satisfy the original assumptions. Only confirmed
matches on every recorded read authorize reuse. -/
def Cache.hit (c : Cache a valid) (cmp : Comparison I) (v : World I) (_ : valid v) :=
  c.result.2.all fun q => cmp.same q (c.world q) (v q)

/-- For every cache hit, evaluation in the new world reproduces both value and trace.
Sound comparison on the recorded reads gives the agreement required by stability. -/
theorem Cache.reuse (c : Cache a valid) (cmp : Comparison I) (v : World I)
    (hv : valid v) (h : c.hit cmp v hv) : a.run.eval v = c.result := by
  have agree : Agree c.world v (a.run.eval c.world).2 := by
    rw [c.exactRun]
    exact fun q hq => cmp.sound _ _ _ (List.all_eq_true.mp h q hq)
  exact (a.stable _ _ agree).symm.trans c.exactRun

/-- Require the same assumptions at the new assignment. Recompute if any dependency
changed or lacks a positive comparison. -/
def Cache.refresh (c : Cache a valid) (cmp : Comparison I) (v : World I) (hv : valid v) :
    Cache a valid :=
  if h : c.hit cmp v hv then ⟨v, hv, c.result, c.reuse cmp v hv h⟩ else save a valid v hv

/-- Every refreshed cache returns the exact new evaluation, including its new read list,
whether or not the old entry was reused. Both paths record the new assignment. -/
theorem Cache.refresh_ok (c : Cache a valid) (cmp : Comparison I) (v : World I) (hv : valid v) :
    (c.refresh cmp v hv).result = a.run.eval v := by
  have h := (c.refresh cmp v hv).exactRun.symm
  have e : (c.refresh cmp v hv).world = v := by unfold refresh; split <;> rfl
  rwa [e] at h

/-! For a static bound use {name}`bounded`. For data-dependent reads, combine
{name}`read` with {name}`andThen`. For example {lean}`fun (a : Tracked I Nat) => a.andThen
(fun n => constant (n+1))` retains exactly the reads of its argument. -/
end Tracked
end BelayFoundations
