module

public import Belay.Sqlite.Model.Resolution.Scope.NameTraceTypes

public section

set_option doc.verso true

/-! The monad that threads the name trace through the resolver. A traced computation is an
{lit}`Except` result together with the occurrences that it recorded. The trace survives an
error, so a failed resolution still says which names it decided before it failed. Every resolver
function that decides a name is the projection ({lit}`Traced.drop`) of its traced form, so the
trace and the resolved statement agree by construction. -/

namespace Belay.Sqlite.Model

/-- A computation that fails with {lit}`ε` or gives an {lit}`α`, and records name occurrences on
the way. After a failure the trace holds the occurrences recorded before it. -/
structure Traced (ε α : Type) where
  /-- The outcome without the trace: the function that a resolver function projects to. -/
  drop : Except ε α
  /-- The occurrences recorded, in the order in which the resolver reached them. -/
  trace : NameTrace

/-- Prefix the path of an occurrence. -/
def NameOccurrence.under (prefix_ : List Nat) (occurrence : NameOccurrence) : NameOccurrence :=
  { occurrence with path := prefix_ ++ occurrence.path }

namespace Traced
variable {ε ε' α β : Type}

/-- A success with no occurrence. -/
def ok (value : α) : Traced ε α := ⟨.ok value, []⟩

/-- A failure with no occurrence. -/
def error (issue : ε) : Traced ε α := ⟨.error issue, []⟩

/-- Run a computation, then the one that its value selects, keeping both traces; after a failure
the second does not run. -/
protected def bind (first : Traced ε α) (next : α → Traced ε β) : Traced ε β :=
  match first.drop with
  | .error issue => ⟨.error issue, first.trace⟩
  | .ok value => ⟨(next value).drop, first.trace ++ (next value).trace⟩

/-- The traced computations form a monad: {lit}`bind` joins the traces in order, and a failure ends the
computation with the trace so far. -/
instance : Monad (Traced ε) where
  pure := Traced.ok
  bind := Traced.bind

/-- Recover from a failure; the trace of the failed computation stays. -/
protected def tryCatch (first : Traced ε α) (handler : ε → Traced ε α) : Traced ε α :=
  match first.drop with
  | .error issue => ⟨(handler issue).drop, first.trace ++ (handler issue).trace⟩
  | .ok value => ⟨.ok value, first.trace⟩

/-- A traced computation can throw an issue and recover from it; the trace of the failed part stays. -/
instance : MonadExceptOf ε (Traced ε) where
  throw := Traced.error
  tryCatch := Traced.tryCatch

/-- A computation without a trace, such as a lookup that decides no name. -/
def lift (result : Except ε α) : Traced ε α := ⟨result, []⟩

/-- A result without a trace can run inside a traced computation. -/
instance : MonadLift (Except ε) (Traced ε) := ⟨Traced.lift⟩

/-- Record one occurrence. -/
def record (occurrence : NameOccurrence) : Traced ε Unit := ⟨.ok (), [occurrence]⟩

/-- Record several occurrences, in order. -/
def recordAll (occurrences : NameTrace) : Traced ε Unit := ⟨.ok (), occurrences⟩

/-- Change the type of the failure; the trace stays. -/
def mapError (change : ε → ε') (computation : Traced ε α) : Traced ε' α :=
  ⟨computation.drop.mapError change, computation.trace⟩

/-- Change the value; the trace stays. -/
protected def map (change : α → β) (computation : Traced ε α) : Traced ε β :=
  ⟨computation.drop.map change, computation.trace⟩

/-- Failures that carry node paths, so that a computation of a child can be moved below the
node of its parent. -/
class Underable (ε : Type) where
  /-- Prefix the paths of the failure. -/
  under : List Nat → ε → ε

/-- Move a computation below a child node: the paths of its failure and of its occurrences get the
prefix of the child. -/
def under [Underable ε] (prefix_ : List Nat) (computation : Traced ε α) : Traced ε α :=
  ⟨computation.drop.mapError (Underable.under prefix_), computation.trace.map (NameOccurrence.under prefix_)⟩

/-- Move the occurrences below a child node and keep the failure as it is. -/
def underTrace (prefix_ : List Nat) (computation : Traced ε α) : Traced ε α :=
  ⟨computation.drop, computation.trace.map (NameOccurrence.under prefix_)⟩

end Traced
end Belay.Sqlite.Model
