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

/-- Membership of the observed reply in the set of permitted replies. -/
inductive Conformance where
  /-- The recorded observation has a witness. -/
  | permitted
  /-- The recorded observation is excluded. -/
  | forbidden
  /-- Neither claim has been established. -/
  | undecided
  deriving DecidableEq, Repr

/-- Cardinality of the reply set before filtering on the recorded reply. -/
inductive Uniqueness where
  /-- There is exactly one projected observation. -/
  | unique
  /-- At least two projected observations are possible. -/
  | multiple
  /-- Neither claim has been established. -/
  | undecided
  deriving DecidableEq, Repr

/-- Separate exhaustive observation evidence from exhaustive recovery
of the states compatible with the recorded reply. -/
structure Coverage where
  /-- Every observable reply has been considered. -/
  observations : Bool
  /-- Every compatible successor has been retained or accounted for. -/
  successors : Bool
  deriving DecidableEq, Repr

/-- Keep at most two distinct projected answers. They suffice to
establish multiplicity even when the remaining frontier is unknown. -/
inductive Diversity (α : Type) where
  /-- No observation yet. -/
  | none
  /-- Only this observation so far. -/
  | one (value : α)
  /-- Two witnesses. Further observations need no extra storage. -/
  | multiple (first second : α)
  deriving DecidableEq, Repr

/-- Accumulate a membership check separately from diversity. A third
answer can be the first to match the recording. -/
structure Evidence (α : Type) where
  /-- Whether a recorded match was seen. -/
  matched : Bool := false
  /-- Observations before restriction to the recording. -/
  replies : Diversity α := .none
  deriving DecidableEq, Repr

namespace Evidence

/-- Add one observation to the evidence for a fixed recording. -/
@[expose] def record [DecidableEq A] (e : Evidence A) (wanted value : A) : Evidence A :=
  { matched := e.matched || decide (wanted = value)
    replies := match e.replies with
      | .none => .one value
      | .one a => if a = value then .one a else .multiple a value
      | .multiple a b => .multiple a b }

/-- A match is definitive. A miss needs exhaustive observation evidence.
The caller must establish that the prefix has a possible history. -/
@[expose] def conformance (e : Evidence A) (coverage : Coverage) : Conformance :=
  if e.matched then .permitted
  else if coverage.observations then .forbidden else .undecided

/-- A singleton requires both existence and observation coverage.
No compatible successor need remain after filtering. -/
@[expose] def uniqueness (e : Evidence A) (coverage : Coverage) : Uniqueness :=
  match e.replies with
  | .none => .undecided
  | .one _ => if coverage.observations then .unique else .undecided
  | .multiple .. => .multiple

end Evidence
end Belay.Core.Symbolic

namespace Belay.Core.Symbolic

/-- Combine step coverage with incoming successor coverage. A lost
earlier alternative can change either the possible replies or the
compatible successors, even when this step examines all retained states. -/
@[expose] def Coverage.after (step : Coverage) (incoming : Bool) : Coverage :=
  ⟨incoming && step.observations, incoming && step.successors⟩

end Belay.Core.Symbolic

namespace Belay.Core.Symbolic

/-- Fold projected executions into observation evidence and a bounded
list of compatible successors. Exhausting storage leaves the observations
available for this call and restricts coverage for subsequent calls. -/
structure Selection (A S : Type) where
  /-- All observations, including mismatches and overflow. -/
  evidence : Evidence A := {}
  /-- Matching states in reverse discovery order. -/
  retained : List S := []
  /-- Remaining state allowance, or no bound. -/
  remaining : Option Nat := none
  /-- A matching state exceeded the allowance. -/
  dropped : Bool := false

namespace Selection
variable {A S : Type}

/-- Collect one execution. Charge a slot only for a retained match.
For example, zero remaining slots still allow a new membership witness. -/
@[expose] def push [DecidableEq A] (wanted : A) (acc : Selection A S)
    (pair : A × S) : Selection A S :=
  let next := { acc with evidence := acc.evidence.record wanted pair.1 }
  if wanted = pair.1 then
    match acc.remaining with
    | some 0 => { next with dropped := true }
    | limit => { next with retained := pair.2 :: acc.retained, remaining := limit.map Nat.pred }
  else next

/-- Check every projected reply before filtering the corresponding
successors. The step's search limits apply separately from retention. -/
@[expose] def collect [DecidableEq A] (wanted : A) (pairs : List (A × S))
    (limit : Option Nat := none) : Selection A S :=
  pairs.foldl (push wanted) { remaining := limit }

/-- Keep the incoming observation flag. Require both incoming successor
coverage and no dropped state for outgoing successor coverage. -/
@[expose] def coverage (acc : Selection A S) (prior : Coverage) : Coverage :=
  { prior with successors := prior.successors && !acc.dropped }

end Selection
end Belay.Core.Symbolic
