import Belay.Sqlite.Model.Bags.Choice

set_option doc.verso true

/-!
# DISTINCT under a collation

DISTINCT keeps one row of each class of rows that a collation calls the same. When a class
holds different rows, for example 'a' and 'A' under NOCASE, the row that SQLite keeps depends
on the order of the rows. When the collation identifies only equal rows, DISTINCT is
deterministic.
-/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α : Type}

/-- One step of {lit}`firstOfEach`: keep {lit}`x` when no kept row is in the class of {lit}`x`. -/
def keepFirst (same : α → α → Bool) (kept : List α) (x : α) : List α :=
  if kept.any (same · x) then kept else kept ++ [x]

/-- One row of each class under {lit}`same`, in arrangement order: the first row of each class. -/
def firstOfEach (same : α → α → Bool) (l : List α) : List α :=
  l.foldl (keepFirst same) []

/-- DISTINCT under a collation: one row of each class. Which row SQLite keeps depends on the
arrangement that its plan produces. For example, under NOCASE the bag of {lit}`['a', 'A']`
gives the bag of {lit}`['a']` or the bag of {lit}`['A']`. Without a collation, use {lit}`(· == ·)`. -/
def distinct (same : α → α → Bool) (b : Bag α) : ND (Bag α) :=
  (fun l => ofList (firstOfEach same l)) <$> b.arrange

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

/-- For each {lit}`same` and bag {lit}`b`: if {lit}`same` is equality on the rows of {lit}`b`, then DISTINCT
under {lit}`same` on {lit}`b` is deterministic.
Proof sketch: on the bag of a list {lit}`l`. For each arrangement, the first row of each class has
no duplicates and has the members of the arrangement, which are the members of {lit}`l`
({lit}`foldl_keepFirst`). Two lists without duplicates and with the same members are permutations of
each other, so each arrangement gives the bag of the result for {lit}`l`. -/
theorem distinct_deterministic (same : α → α → Bool) (b : Bag α)
    (identifies : ∀ x ∈ b, ∀ y ∈ b, same x y = true ↔ x = y) :
    ∃ c, b.distinct same = pure c := by
  obtain ⟨l, rfl⟩ := exists_ofList b
  have facts (m : List α) (pm : m.Perm l) := foldl_keepFirst same (· ∈ ofList l)
    (fun x y hx hy => identifies x hx y hy) m [] (by simp) (fun x hx => pm.mem_iff.mp hx)
    List.nodup_nil
  refine ⟨ofList (firstOfEach same l), ND.ext fun c => ⟨?_, fun e => ⟨l, rfl, e⟩⟩⟩
  rintro ⟨m, eq, rfl⟩
  have pm := ofList_eq_iff.mp eq
  obtain ⟨ndm, memm⟩ := facts m pm
  obtain ⟨ndl, meml⟩ := facts l (.refl l)
  refine ofList_eq_iff.mpr ((List.perm_ext_iff_of_nodup ndm ndl).mpr fun a => ?_)
  simp only [memm, meml, pm.mem_iff]

/-- For a type with a lawful {lit}`==` and each bag {lit}`b`: DISTINCT under {lit}`==` on {lit}`b` is
deterministic. -/
theorem distinct_beq_deterministic [BEq α] [LawfulBEq α] (b : Bag α) :
    ∃ c, b.distinct (· == ·) = pure c :=
  distinct_deterministic _ b fun _ _ _ _ => beq_iff_eq

end Bag

end Belay.Sqlite.Model.Bags
