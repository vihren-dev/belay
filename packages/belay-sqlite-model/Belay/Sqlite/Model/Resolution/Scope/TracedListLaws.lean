module

public import Belay.Sqlite.Model.Resolution.Scope.TracedList
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Scope.TracedList
import all Belay.Sqlite.Model.Resolution.Scope.Traced

public section

set_option doc.verso true

/-! Collecting or settling occurrences preserves the values and failures of list traversal. -/

namespace Belay.Sqlite.Model

/-- For every computation: keeping its occurrences only on failure does not change the result. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_keepOnFailure (computation : Traced ε α) :
    computation.keepOnFailure.drop = computation.drop := by rfl

/-- For every change and computation: changing the occurrences does not change the result. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_mapOccurrences (change : NameOccurrence → NameOccurrence)
    (computation : Traced ε α) : (computation.mapOccurrences change).drop = computation.drop := by rfl

/-- For every computation: settling its occurrences does not change the result. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_settle (computation : Traced ε α) : computation.settle.drop = computation.drop := by rfl

/-- For every step function and list: the projection of {name}`Traced.mapAll` is the {lit}`mapM` of the
projected step. Proof sketch: induction on the list; push the projection through the monad. -/
@[traced_drop] theorem Traced.drop_mapAll (step : α → Traced ε β) (items : List α) :
    (Traced.mapAll step items).drop = items.mapM fun item => (step item).drop := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [Traced.mapAll, Traced.drop_bind, Traced.drop_pure, ih, List.mapM_cons]

/-- For every step function, start state and list: the projection of {name}`Traced.foldAll` is the
{lit}`foldlM` of the projected step. Proof sketch: induction on the list, generalizing the state; push
the projection through the monad. -/
@[traced_drop] theorem Traced.drop_foldAll (step : β → α → Traced ε β) (start : β) (items : List α) :
    (Traced.foldAll step start items).drop = items.foldlM (fun state item => (step state item).drop) start := by
  induction items generalizing start with
  | nil => rfl
  | cons item rest ih =>
    simp only [Traced.foldAll, Traced.drop_bind, ih, List.foldlM_cons]

end Belay.Sqlite.Model
