module

public section

set_option doc.verso true

/-!
# Nondeterministic results

A query denotes the set of results that SQLite may give. {lit}`ND α` is that set, given as a
predicate on {lit}`α`. The monad structure composes the steps of a query plan: a later step may
depend on the result that an earlier step gave.
-/

namespace Belay.Sqlite.Model.Bags

/-- The results that a computation may give. SQLite may return any of them. -/
@[expose] def ND (α : Type) : Type := α → Prop

/-- The monad of result sets. {lit}`pure a` permits only {lit}`a`. {lit}`m >>= f` permits each result of
{lit}`f a`, for each result {lit}`a` that {lit}`m` permits. -/
instance : Monad ND where
  pure a := fun b => b = a
  bind m f := fun b => ∃ a, m a ∧ f a b

end Belay.Sqlite.Model.Bags
