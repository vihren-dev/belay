module

public import Belay.Sqlite.Model.Bags.NDOrder
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.NDOrder

public section

set_option doc.verso true

/-! Order and certainty laws for nondeterministic computations. -/

namespace Belay.Sqlite.Model.Bags

namespace ND
variable {α β : Type}

/-- For each {lit}`a`: {lit}`pure a` is certain. -/
theorem certain_pure (a : α) : Certain (pure a : ND α) := ⟨a, rfl⟩

/-- For each {lit}`m`: {lit}`m` is certain if and only if there is a result {lit}`a` such that
{lit}`m` permits {lit}`a` and each result that {lit}`m` permits is {lit}`a`.
Proof sketch: by {name}`ND.ext`, two result sets with the same results are equal. -/
theorem certain_iff (m : ND α) : Certain m ↔ ∃ a, m a ∧ ∀ b, m b → b = a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl, fun _ h => h⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, ext fun b => ⟨hb b, fun e => e ▸ ha⟩⟩

/-- For each {lit}`m` and {lit}`f`: if {lit}`m` is certain and {lit}`f a` is certain for each result
{lit}`a` of {lit}`m`, then {lit}`m >>= f` is certain.
Proof sketch: {lit}`pure a >>= f` is {lit}`f a`. -/
theorem certain_bind {m : ND α} {f : α → ND β} (hm : Certain m)
    (hf : ∀ a, m a → Certain (f a)) : Certain (m >>= f) := by
  obtain ⟨a, rfl⟩ := hm
  rw [pure_bind]
  exact hf a rfl

/-- For all {lit}`m₁` and {lit}`m₂`: {lit}`m₁ ≤ m₂` if and only if {lit}`m₂` permits each result
that {lit}`m₁` permits. -/
theorem le_iff (m₁ m₂ : ND α) : m₁ ≤ m₂ ↔ ∀ a, m₁ a → m₂ a := by rfl

/-- For each computation {lit}`m`: {lit}`m ≤ m`, that is, {lit}`m` permits each result that it
permits. -/
theorem le_refl (m : ND α) : m ≤ m := fun _ h => h

/-- For all computations {lit}`m₁`, {lit}`m₂` and {lit}`m₃`: if {lit}`m₂` permits each result that
{lit}`m₁` permits, and {lit}`m₃` permits each result that {lit}`m₂` permits, then {lit}`m₃` permits
each result that {lit}`m₁` permits. -/
theorem le_trans {m₁ m₂ m₃ : ND α} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃) : m₁ ≤ m₃ :=
  fun a h => h₂ a (h₁ a h)

/-- For all computations {lit}`m₁` and {lit}`m₂`: if each of them permits each result that the
other permits, then they are equal, that is, they permit the same results. -/
theorem le_antisymm {m₁ m₂ : ND α} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₁) : m₁ = m₂ :=
  ext fun a => ⟨h₁ a, h₂ a⟩

/-- For all {lit}`m₁`, {lit}`m₂`, {lit}`f₁` and {lit}`f₂`: if {lit}`m₁ ≤ m₂` and {lit}`f₁ a ≤ f₂ a`
for each {lit}`a`, then {lit}`m₁ >>= f₁ ≤ m₂ >>= f₂`. A composition of steps that each permit fewer
results permits fewer results.
Proof sketch: a result of {lit}`m₁ >>= f₁` comes from a result {lit}`a` of {lit}`m₁` and a result of
{lit}`f₁ a`; the inclusions move both to {lit}`m₂` and {lit}`f₂ a`. -/
theorem bind_mono {m₁ m₂ : ND α} {f₁ f₂ : α → ND β} (hm : m₁ ≤ m₂) (hf : ∀ a, f₁ a ≤ f₂ a) :
    m₁ >>= f₁ ≤ m₂ >>= f₂ :=
  fun _ ⟨a, ha, hb⟩ => ⟨a, hm a ha, hf a _ hb⟩

/-- For all {lit}`m`, {lit}`f`, {lit}`a` and {lit}`b`: if {lit}`m` permits {lit}`a` and {lit}`f a`
permits {lit}`b`, then {lit}`m >>= f` permits {lit}`b`. A result of each step gives a result of the
composition. -/
theorem bind_of_apply {m : ND α} {f : α → ND β} {a : α} {b : β} (ha : m a) (hb : f a b) :
    (m >>= f) b :=
  ⟨a, ha, hb⟩

end ND

end Belay.Sqlite.Model.Bags
