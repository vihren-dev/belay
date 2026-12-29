import BelayRelational.Keys.Laws

set_option doc.verso true

/-! Small clients for grouping and display, without any dialect imports. -/
namespace KeysClient
open Belay.Relational BelayFoundations Keys

/-- Only the ASCII examples below are intended. This is no general collation. -/
def foldA (x : String) := if x = "A" then "a" else x

/-- Classify by spelling alone. -/
def folded (row : String × Nat) := foldA row.1

/-- Filter before classification to exercise sparse source identities. -/
def sample := (Family.ofList [("skip",0),("A",7),("a",9),("a",9)]).select (·.2 > 0)

/-- Case folding merges both spellings into one class. -/
example : (groups folded sample).domain.ids = ["a"] := by decide
/-- Restriction preserves the IDs of all group members. -/
example : (fiber folded sample "a").domain.ids = [1,2,3] := by decide
/-- Repeated values each contribute a group member. -/
example : (members folded sample.rows "a").length = 3 := by decide
/-- An absent class has no entry in the grouped family. -/
example : ((groups folded sample).lookup? "missing").isNone := by decide

/-- Read both fields from the same original occurrence. -/
def display (s : Section folded sample) :=
  ((representatives s).lookup? "a").map fun o => (o.key,o.value.1,o.value.2)

/-- The first pick must preserve the original spelling, ID and score. -/
example : display (first folded sample) = some (1,"A",7) := by decide

/-- A second policy picks the last member, even if its payload is repeated. -/
def lastPick := choose folded sample fun c =>
  let h := List.length_pos_iff.mpr (nonempty folded sample c)
  ⟨_,Nat.sub_one_lt_of_lt h⟩

/-- The last pick must use the final duplicate. -/
example : display lastPick = some (3,"a",9) := by decide

/-- Combining the spelling of one source with the score of another is impossible. -/
example (s : Section folded sample) (i : Nat) : display s ≠ some (i,"A",9) := by
  let c : Present folded sample := ⟨"a",by decide⟩
  unfold display
  rw [show (representatives s).lookup? "a" = _ from lookup_representatives s c]
  have h := (s.pick c).property
  generalize (s.pick c).val = o at *
  change o ∈ [⟨1,("A",7)⟩,⟨2,("a",9)⟩,⟨3,("a",9)⟩] at h
  simp at h
  rcases h with rfl | rfl | rfl <;> simp

/-- Even a correct normalized label may be absent from the source values. -/
example : (labels foldA ["A"]).ids = ["a"] ∧
    (representatives (first foldA (Family.ofList ["A"]))).rows.map
      Occurrence.value = ["A"] := by decide

/-- A present nullable label and an absent label remain distinguishable. -/
example : let r := Family.ofList [none, some 1, none]
          ((groups id r).lookup? none).map Family.rows = some [none,none] ∧
          ((groups id r).lookup? (some 0)).isNone := by decide

/-- Empty input requires no witness even when no payload can exist. -/
example : (representatives (first (fun _ : Empty => 0)
    (Family.empty : Family Nat Empty))).rows = [] := rfl

/-- A constant bucket covers equality yet merges different numbers. -/
example : Covers (@Eq Nat) (fun _ => ()) (fun _ => ()) ∧
    ¬ Exact (byKey (@id Nat)) (fun _ => ()) :=
  ⟨fun _ _ _ => rfl, fun h => Nat.zero_ne_one ((h 0 1).mp rfl)⟩

/-- Classifying by a strict nullable match would violate reflexivity. -/
example : ¬ ∃ k : Option Nat → Nat, ∀ x y, k x = k y ↔ x = y ∧ x ≠ none := by
  rintro ⟨k,h⟩
  exact ((h none none).mp rfl).2 rfl

end KeysClient
