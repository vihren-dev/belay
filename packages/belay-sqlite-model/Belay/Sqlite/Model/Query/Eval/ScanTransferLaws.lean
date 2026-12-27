module

public import Belay.Sqlite.Model.Query.Eval.SchemaRead
import all Belay.Sqlite.Model.Query.Eval.SchemaRead
import Belay.Sqlite.Model.Catalog

public section

set_option doc.verso true

/-! Row changes preserve the availability of the physical scan frame. -/

namespace Belay.Sqlite.Model

/-- If each present schema has a counterpart with the same catalog,
each successful operand lookup in the first family succeeds in the second.
Proof sketch: table existence depends only on the catalog entry. -/
private theorem scanInput_transfer {a b : Schemas Database}
    (same : ∀ slot u, a.get slot = some u → ∃ v, b.get slot = some v ∧ u.catalog = v.catalog)
    (input : ObjectRef × Nat) {x} (ok : scanInput a input = some x) :
    ∃ y, scanInput b input = some y := by
  rcases input with ⟨⟨origin, pos⟩, n⟩
  cases origin with
  | initial => contradiction
  | current slot =>
    cases get : a.get slot with
    | none => simp [scanInput, get] at ok
    | some u =>
      obtain ⟨v, other, cat⟩ := same slot u get
      cases obj : u.catalog[pos]? <;> cases tbl : u.catalog.tableAt pos <;>
        simp [scanInput, TableRef.read, get, other, Database.table_eq, ← cat, obj, tbl] at ok ⊢

/-- For any two partial functions on the same inputs, if every success of
the first gives a success of the second, a successful traversal transfers.
Proof sketch: transfer the front and recurse on the rest. -/
private theorem mapM_transfer {A B : Type} (f g : A → Except Nat B)
    (step : ∀ x y, f x = .ok y → ∃ z, g x = .ok z)
    (xs : List A) {ys} (ok : xs.mapM f = .ok ys) : ∃ zs, xs.mapM g = .ok zs := by
  induction xs generalizing ys with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at ok ⊢
    cases head : f x <;> rw [head] at ok
    · contradiction
    cases rest : xs.mapM f <;> rw [rest] at ok
    · contradiction
    obtain ⟨_, a⟩ := step _ _ head
    obtain ⟨_, b⟩ := ih rest
    rw [a, b]
    exact ⟨_, rfl⟩

/-- For any input list and two families, suppose each schema in the
first occurs in the second with the same catalog. If the two base catalogs
agree, every successful {name}`scanFrame` on the first family gives a
successful scan on the second. For example, replacing rows may change
the resulting frame. A failed first scan gives no guarantee.
Proof sketch: the base catalog fixes the operand numbers. Transfer
each operand lookup, then transfer the traversal. -/
theorem scanFrame_transfer {a b : Schemas Database}
    (same : ∀ slot u, a.get slot = some u → ∃ v, b.get slot = some v ∧ u.catalog = v.catalog)
    {inputs : List ObjectRef} {u v first : Database} (cat : u.catalog = v.catalog)
    (ok : scanFrame inputs a u = .ok first) : ∃ second, scanFrame inputs b v = .ok second := by
  let fetch := fun images (input : ObjectRef × Nat) => match scanInput images input with
    | some scan => Except.ok scan
    | none => Except.error (input.2 + 1)
  have step : ∀ x y, fetch a x = .ok y → ∃ z, fetch b x = .ok z := by
    intro x y h
    unfold fetch at *
    split at h
    · rename_i _ hit
      obtain ⟨_, other⟩ := scanInput_transfer same x hit
      rw [other]
      exact ⟨_, rfl⟩
    · contradiction
  unfold scanFrame at ok ⊢
  rw [← cat]
  split
  · exact ⟨_, rfl⟩
  · rename_i nonempty
    rw [ite_eq_right nonempty] at ok
    cases src : (inputs.zipIdx u.catalog.length).mapM (fetch a) with
    | error =>
      unfold fetch at src
      erw [src] at ok
      contradiction
    | ok scans =>
      obtain ⟨_, dst⟩ := mapM_transfer _ _ step _ src
      unfold fetch at dst
      erw [dst]
      exact ⟨_, rfl⟩

end Belay.Sqlite.Model
