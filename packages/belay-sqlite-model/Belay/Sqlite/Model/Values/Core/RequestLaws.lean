module

public import Belay.Sqlite.Model.Values.Core.Requests

public section

set_option doc.verso true

/-! Validation and sampling use the same domain as the relational interpreter. -/

namespace Belay.Sqlite.Model
open Belay.Core.Effects
namespace SqliteRequest

/-- For every SQLite request kind and typed answer, the validator accepts
the answer exactly when the kind permits it. Proof sketch: specialize
{name}`decide_eq_true_iff` to the domain of the question. -/
theorem accepts_iff {α : Type} (k : SqliteRequest α) (x : α) :
    k.accepts x = true ↔ k.permits x :=
  decide_eq_true_iff

/-- Every sample belongs to the domain of the question that produced it.
Proof sketch: only engine choices return values, both legal by construction. -/
theorem sample_sound {α : Type} (k : SqliteRequest α) {x : α}
    (h : k.sample = some x) : k.permits x := by
  cases k <;> simp [sample] at h
  · subst x
    exact List.Perm.refl _
  · trivial

/-- For every kind, sampling gives a value exactly for engine choices.
Proof sketch: compare the sample and origin for each of the four kinds. -/
theorem sample_isSome_iff {α : Type} (k : SqliteRequest α) :
    k.sample.isSome = true ↔ k.origin = .engine := by
  cases k <;> simp [sample, origin]

end SqliteRequest
end Belay.Sqlite.Model
