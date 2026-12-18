module

public import Belay.Sqlite.Model.Resolution.Scope.ResolveAll
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Scope.ResolveAll
import all Belay.Sqlite.Model.Resolution.Scope.Traced

public section

set_option doc.verso true

/-! Resolving a list with a trace stops at the same item as ordinary resolution. -/

namespace Belay.Sqlite.Model

/-- For every item function, start and list: the projection of {name}`resolveAllFromTraced` is
{name}`resolveAllFrom` of the projected item function. Proof sketch: induction on the list. -/
@[traced_drop] theorem Traced.drop_resolveAllFromTraced (resolveOne : Nat → α → Traced ε β) (start : Nat)
    (items : List α) :
    (resolveAllFromTraced resolveOne start items).drop = resolveAllFrom (fun position item => (resolveOne position item).drop) start items := by
  induction items generalizing start with
  | nil => rfl
  | cons item rest ih =>
    simp only [resolveAllFromTraced, resolveAllFrom, Traced.drop_bind, Traced.drop_pure, ih]

/-- For every item function and list: the projection of {name}`resolveAllTraced` is
{name}`resolveAll` of the projected item function. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_drop] theorem Traced.drop_resolveAllTraced (resolveOne : Nat → α → Traced ε β) (items : List α) :
    (resolveAllTraced resolveOne items).drop = resolveAll (fun position item => (resolveOne position item).drop) items :=
  Traced.drop_resolveAllFromTraced resolveOne 0 items

end Belay.Sqlite.Model
