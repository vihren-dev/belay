import Belay.Sqlite.Model.Queries.Steps.DerivedSourceLaws

set_option doc.verso true

/-! Check derived joins on empty and repeated inputs, outer padding, and the initial database. -/

namespace Belay.Sqlite.Model.Resolved.DerivedSourceExamples

open Bags

/-- The state before the first source. -/
private def seed : SourceBag := ⟨Bag.ofList [[]], 0, .none, []⟩

/-- Each example occurrence reads index zero and contributes one column. -/
private def source (kind : JoinKind) : QuerySource := ⟨kind, .subquery 0 1, none⟩

/-- A child ranking containing one integer. -/
private def single (n : Int) : Ranked (List Value) := [Bag.ofList [[.integer n]]]

/-- A successful child with zero rows gives a successful empty inner join. -/
example : (source .inner).sourceMeaning (.plain 0) {} none seed (fun _ => pure [])
    ⟨Bag.ofList [], 1, .none, []⟩ := ⟨[], rfl, rfl⟩

/-- If the child has no successful ranking, the inner join permits no next state. -/
example (next : SourceBag) : ¬ (source .inner).sourceMeaning (.plain 0) {} none seed
    (fun _ _ => False) next := fun ⟨_, impossible, _⟩ => impossible

/-- Both reads of index zero choose from the same relation. The first can supply 1 and the
second 2. The second still receives the empty enclosing row. -/
example : let child := fun (outer : List Value) (r : Ranked (List Value)) =>
            outer = [] ∧ (r = single 1 ∨ r = single 2)
    ((source .inner).sourceMeaning (.plain 0) {} none seed child >>= fun next =>
      (source .inner).sourceMeaning (.plain 0) {} none next child)
      ⟨Bag.ofList [[.integer 1, .integer 2]], 2, .none, []⟩ :=
  ⟨_, ⟨single 1, ⟨rfl, Or.inl rfl⟩, rfl⟩, ⟨single 2, ⟨rfl, Or.inr rfl⟩, rfl⟩⟩

/-- A right join on an empty left input retains the enclosing cell and pads only the missing
local cell. The incoming fault survives the join. -/
example : let state : SourceBag := ⟨Bag.ofList [], 2, .may, [.integer 7]⟩
    (source .right).sourceMeaning (.plain 0) {} none state (fun _ => pure (single 3))
      ⟨Bag.ofList [[.integer 7, .null, .integer 3]], 3, .may, [.integer 7]⟩ :=
  ⟨single 3, rfl, rfl⟩

/-- A one-row initial table. The current database in the example has no such table. -/
private def initial : Database :=
  let shape : CatalogTable := { columns := [{ name := name! "x", declaredType := none }] }
  { catalog := [{ name := name! "t", entry := .table shape }],
    rows := [[⟨1, [.integer 9]⟩]] }

/-- The initial table supplies its stored row even when the child relation permits nothing. -/
example : let join : QuerySource := ⟨.inner, .initialTable 0, none⟩
    join.sourceMeaning (.plain 0) {} (some initial) seed (fun _ _ => False)
      ⟨Bag.ofList [[.integer 9]], 1, .none, []⟩ := rfl

end Belay.Sqlite.Model.Resolved.DerivedSourceExamples
