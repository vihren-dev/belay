module

public section

set_option doc.verso true

/-! Budgeted answer consumption shared by the executable engine
and the proofs about its symbolic representations. -/

namespace Belay.Core.Symbolic

/-- A consumer can stop as soon as it has enough evidence. For example,
a second distinct value disproves uniqueness. Use the continuation constructor
to request all alternatives. -/
inductive Step (Acc : Type) where
  /-- Continue with this accumulated evidence. -/
  | more (acc : Acc)
  /-- Retain this evidence and stop. -/
  | stop (acc : Acc)

/-- Record why an answer fold stopped. Only exhaustion permits exclusion. -/
inductive Stop where
  /-- No further alternatives exist. -/
  | exhausted
  /-- The next attempt exceeds the work limit. -/
  | budget
  /-- The consumer stopped before testing for exhaustion. -/
  | consumer
  deriving DecidableEq, Repr

/-- Progress over alternatives, including rejected probes. For example,
a membership check can stop at the first positive answer. -/
structure Progress (Acc : Type) where
  /-- Evidence accumulated before stopping. -/
  evidence : Acc
  /-- Remaining work units for the next component. -/
  remaining : Nat
  /-- Whether the evidence covers every attempt. -/
  reason : Stop

variable {A B Acc : Type}

/-- Fold successful probes into evidence until the consumer stops or
the work limit prevents further probes. Charge before probing. A rejected probe consumes one unit.
Use a probe that always returns {name}`some` to enumerate without filtering.
Use a zero limit to accept only an empty source. -/
@[expose] def foldAnswers (probe : A → Option B) (accept : Acc → B → Step Acc) :
    List A → Nat → Acc → Progress Acc
  | [], left, acc => ⟨acc, left, .exhausted⟩
  | _ :: _, 0, acc => ⟨acc, 0, .budget⟩
  | x :: xs, n + 1, acc =>
    match probe x with
    | none => foldAnswers probe accept xs n acc
    | some y =>
      match accept acc y with
      | .more next => foldAnswers probe accept xs n next
      | .stop next => ⟨next, n, .consumer⟩

/-- Keep the successful answers of a bounded prefix in source order.
Use {name}`foldAnswers` to consume them without building a list. -/
@[expose] def collect (probe : A → Option B) (xs : List A) (limit : Nat) : Progress (List B) :=
  let p := foldAnswers probe (fun acc b => .more (b :: acc)) xs limit []
  { p with evidence := p.evidence.reverse }

end Belay.Core.Symbolic
