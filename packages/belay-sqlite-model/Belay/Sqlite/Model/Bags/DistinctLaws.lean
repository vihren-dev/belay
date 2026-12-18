module

public import Belay.Sqlite.Model.Bags.Distinct
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Bags.Arrange
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Distinct
import all Belay.Sqlite.Model.Bags.ND

public section

set_option doc.verso true

/-! Laws for duplicate-eliminating bag choices. -/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type}

/-- For each test and input list, first occurrences come from scanning the list in
order and appending only new classes. Proof sketch: unfold the fold and its step. -/
theorem firstOfEach_eq (same : α → α → Bool) (rows : List α) :
    firstOfEach same rows = rows.foldl (fun kept x => if kept.any (same · x) then kept else kept ++ [x]) [] := by
  rfl

/-- For every equality test and input bag, DISTINCT can return an output bag exactly
when some ordering of the input gives that bag by keeping the first of each class.
Proof sketch: reduce the map over arrangements and the choice of first rows. -/
theorem distinct_iff (same : α → α → Bool) (input output : Bag α) :
    input.distinct same output ↔ ∃ rows, ofList rows = input ∧
      output = ofList (firstOfEach same rows) := by
  rfl

/-- For each {lit}`same`, each set of rows {lit}`inside` on which {lit}`same` is equality, and all lists {lit}`l`
and {lit}`kept` of rows in {lit}`inside`: if {lit}`kept` has no duplicates, then the fold of {name}`keepFirst`
over {lit}`l` from {lit}`kept` has no duplicates, and its members are the members of {lit}`kept` and of {lit}`l`.
Proof sketch: induction on {lit}`l`. A step keeps {lit}`x` only when no kept row equals {lit}`x`, so no
duplicate appears, and a step that skips {lit}`x` skips a row that is already kept. -/
theorem foldl_keepFirst (same : α → α → Bool) (inside : α → Prop)
    (identifies : ∀ x y, inside x → inside y → (same x y = true ↔ x = y)) :
    ∀ (l kept : List α), (∀ x ∈ kept, inside x) → (∀ x ∈ l, inside x) → kept.Nodup →
      (l.foldl (keepFirst same) kept).Nodup ∧
        ∀ a, a ∈ l.foldl (keepFirst same) kept ↔ a ∈ kept ∨ a ∈ l := by
  intro l
  induction l with
  | nil => intro kept _ _ nd; exact ⟨nd, fun a => by simp⟩
  | cons x l ih =>
    intro kept hk hl nd
    have hx : inside x := hl x (List.mem_cons_self ..)
    have step : (∀ y ∈ keepFirst same kept x, inside y) ∧ (keepFirst same kept x).Nodup ∧
        ∀ a, a ∈ keepFirst same kept x ↔ a ∈ kept ∨ a = x := by
      unfold keepFirst
      split
      · rename_i h
        obtain ⟨y, hy, hs⟩ := List.any_eq_true.mp h
        obtain rfl : y = x := (identifies y x (hk y hy) hx).mp hs
        exact ⟨hk, nd, fun a => ⟨Or.inl, fun h => h.elim id (· ▸ hy)⟩⟩
      · rename_i h
        have notin : x ∉ kept := fun m =>
          h (List.any_eq_true.mpr ⟨x, m, (identifies x x hx hx).mpr rfl⟩)
        refine ⟨fun y hy => ?_, ?_, fun a => by simp⟩
        · rcases List.mem_append.mp hy with m | m
          · exact hk y m
          · rw [List.mem_singleton.mp m]; exact hx
        · exact List.nodup_append.mpr ⟨nd, by simp, fun a ha b hb e =>
            notin (List.mem_singleton.mp hb ▸ e ▸ ha)⟩
    obtain ⟨hk', nd', mem'⟩ := step
    obtain ⟨ndr, memr⟩ := ih _ hk' (fun y hy => hl y (List.mem_cons_of_mem _ hy)) nd'
    refine ⟨ndr, fun a => ?_⟩
    rw [List.foldl_cons, memr, mem', List.mem_cons, or_assoc]

/-- If the comparison agrees with equality on a list, DISTINCT on its bag permits exactly
the bag of the first member of each class in that list. Each arrangement has the same
members. The comparison ensures the selected list contains each member exactly once. -/
theorem distinct_ofList (same : α → α → Bool) (l : List α)
    (identifies : ∀ x ∈ l, ∀ y ∈ l, same x y = true ↔ x = y) :
    (ofList l).distinct same = pure (ofList (firstOfEach same l)) := by
  have facts (m : List α) (pm : m.Perm l) := foldl_keepFirst same (· ∈ ofList l)
    (fun x y hx hy => identifies x hx y hy) m [] (by simp) (fun x hx => pm.mem_iff.mp hx)
    List.nodup_nil
  refine ND.ext fun c => ⟨?_, fun e => ⟨l, rfl, e⟩⟩
  rintro ⟨m, eq, rfl⟩
  have pm := ofList_eq_iff.mp eq
  obtain ⟨ndm, memm⟩ := facts m pm
  obtain ⟨ndl, meml⟩ := facts l (.refl l)
  refine ofList_eq_iff.mpr ((List.perm_ext_iff_of_nodup ndm ndl).mpr fun a => ?_)
  simp only [memm, meml, pm.mem_iff]

/-- If the comparison agrees with equality on the members of a bag, DISTINCT permits
one result bag. Choose an input list and apply {name}`distinct_ofList`. -/
theorem distinct_deterministic (same : α → α → Bool) (b : Bag α)
    (identifies : ∀ x ∈ b, ∀ y ∈ b, same x y = true ↔ x = y) :
    ∃ c, b.distinct same = pure c := by
  obtain ⟨l, rfl⟩ := exists_ofList b
  exact ⟨_, distinct_ofList same l identifies⟩

/-- For a type with a lawful {lit}`==` and each bag {lit}`b`: DISTINCT under {lit}`==` on {lit}`b` is
deterministic. -/
theorem distinct_beq_deterministic [BEq α] [LawfulBEq α] (b : Bag α) :
    ∃ c, b.distinct (· == ·) = pure c :=
  distinct_deterministic _ b fun _ _ _ _ => beq_iff_eq

/-- For each comparison {lit}`same`, list {lit}`l` and row {lit}`x`: if {name}`firstOfEach`
keeps {lit}`x`, then {lit}`x` is a row of {lit}`l`. Proof sketch: induction on {lit}`l`; a step of
the fold keeps the kept rows and adds at most the next row. -/
theorem mem_of_mem_firstOfEach {α : Type} (same : α → α → Bool) {l : List α} {x : α}
    (kept : x ∈ firstOfEach same l) : x ∈ l := by
  have step : ∀ (l start : List α), x ∈ l.foldl (keepFirst same) start → x ∈ start ∨ x ∈ l := by
    intro l
    induction l with
    | nil => exact fun _ inStart => .inl inStart
    | cons head tail ih =>
      intro start member
      rcases ih _ member with inStart | inTail
      · unfold keepFirst at inStart
        split at inStart
        · exact .inl inStart
        · rcases List.mem_append.mp inStart with old | new
          · exact .inl old
          · exact .inr (List.mem_singleton.mp new ▸ List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ inTail)
  exact (step l [] kept).resolve_left List.not_mem_nil

end Bag

end Belay.Sqlite.Model.Bags
