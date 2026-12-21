module

import Belay.Sqlite.Model.Resolution.Scope.NameTraceSettled
public import Belay.Sqlite.Model.Resolution.Scope.Traced

public section

set_option doc.verso true

/-! Helpers of the traced resolver that change the trace of a computation: keep it only on failure,
change its occurrences, or give each name once. -/

namespace Belay.Sqlite.Model

/-- Keep the occurrences of a computation only when it fails. A name decided by an earlier pass
that a later pass records again keeps its record in the later pass; the earlier pass shows its
names only when it is the one that fails. -/
def Traced.keepOnFailure (computation : Traced ε α) : Traced ε α :=
  ⟨computation.drop, match computation.drop with
    | .ok _ => []
    | .error _ => computation.trace⟩

/-- Change every occurrence of a computation; the result stays. A resolver moves the occurrences of
a copy of a query back to the place of the written query this way. -/
def Traced.mapOccurrences (change : NameOccurrence → NameOccurrence) (computation : Traced ε α) : Traced ε α :=
  ⟨computation.drop, computation.trace.map change⟩

/-- Give each name of the occurrences once ({name}`NameTrace.settled`); the result stays. -/
def Traced.settle (computation : Traced ε α) : Traced ε α :=
  ⟨computation.drop, computation.trace.settled⟩

/-- Run a traced step on each item in order and collect the values; the first failure ends the run and
the trace holds the occurrences of the items up to it. This is {lit}`List.mapM` with a traced step. -/
def Traced.mapAll (step : α → Traced ε β) : List α → Traced ε (List β)
  | [] => pure []
  | item :: rest => do
    let value ← step item
    let values ← Traced.mapAll step rest
    pure (value :: values)

/-- Run a traced step on each item in order, passing the state on; the first failure ends the run.
This is {lit}`List.foldlM` with a traced step. -/
def Traced.foldAll (step : β → α → Traced ε β) : β → List α → Traced ε β
  | state, [] => pure state
  | state, item :: rest => do
    let next ← step state item
    Traced.foldAll step next rest

end Belay.Sqlite.Model
