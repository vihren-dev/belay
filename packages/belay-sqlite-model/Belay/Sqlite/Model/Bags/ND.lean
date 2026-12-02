set_option doc.verso true

/-!
# Nondeterministic results

A query denotes the set of results that SQLite may give. {lit}`ND α` is that set, given as a
predicate on {lit}`α`. The monad structure composes the steps of a query plan: a later step may
depend on the result that an earlier step gave.
-/

namespace Belay.Sqlite.Model.Bags

/-- The results that a computation may give. SQLite may return any of them. -/
def ND (α : Type) : Type := α → Prop

/-- The monad of result sets. {lit}`pure a` permits only {lit}`a`. {lit}`m >>= f` permits each result of
{lit}`f a`, for each result {lit}`a` that {lit}`m` permits. -/
instance : Monad ND where
  pure a := fun b => b = a
  bind m f := fun b => ∃ a, m a ∧ f a b

namespace ND
variable {α β γ : Type}

/-- For all {lit}`a` and {lit}`b`: {lit}`pure a` permits {lit}`b` if and only if {lit}`b = a`.
Proof sketch: by the definition of {lit}`pure`. -/
@[simp] theorem pure_apply (a b : α) : (pure a : ND α) b ↔ b = a := Iff.rfl

/-- For all {lit}`m`, {lit}`f` and {lit}`b`: {lit}`m >>= f` permits {lit}`b` if and only if there is a result {lit}`a` of
{lit}`m` such that {lit}`f a` permits {lit}`b`.
Proof sketch: by the definition of {lit}`>>=`. -/
@[simp] theorem bind_apply (m : ND α) (f : α → ND β) (b : β) :
    (m >>= f) b ↔ ∃ a, m a ∧ f a b := Iff.rfl

/-- For all {lit}`f`, {lit}`m` and {lit}`b`: {lit}`f <$> m` permits {lit}`b` if and only if {lit}`b = f a` for a result {lit}`a`
of {lit}`m`.
Proof sketch: by definition, {lit}`f <$> m` is {lit}`m >>= fun a => pure (f a)`. -/
@[simp] theorem map_apply (f : α → β) (m : ND α) (b : β) :
    (f <$> m) b ↔ ∃ a, m a ∧ b = f a := Iff.rfl

/-- For all result sets {lit}`m₁` and {lit}`m₂`: if they permit the same results, then they are
equal.
Proof sketch: function extensionality, and propositional extensionality for each result. -/
theorem ext {m₁ m₂ : ND α} (same : ∀ a, m₁ a ↔ m₂ a) : m₁ = m₂ :=
  funext fun a => propext (same a)

/-- The result sets obey the monad laws. Each law is a short argument about {lit}`∃` and {lit}`=`. -/
instance : LawfulMonad ND := LawfulMonad.mk' ND
  (id_map := fun _ => ext fun b => ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨b, h, rfl⟩⟩)
  (pure_bind := fun x _ => ext fun _ => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨x, rfl, h⟩⟩)
  (bind_assoc := fun _ _ _ => ext fun _ =>
    ⟨fun ⟨_, ⟨a, ma, fab⟩, gbc⟩ => ⟨a, ma, _, fab, gbc⟩,
     fun ⟨a, ma, b, fab, gbc⟩ => ⟨b, ⟨a, ma, fab⟩, gbc⟩⟩)

end ND

end Belay.Sqlite.Model.Bags
