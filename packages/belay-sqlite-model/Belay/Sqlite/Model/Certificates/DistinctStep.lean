import Belay.Sqlite.Model.Certificates.Arrange
import Belay.Sqlite.Model.Certificates.CertaintyParts
import Belay.Sqlite.Model.Certificates.Through
import Belay.Sqlite.Model.Certificates.Transport
import Belay.Sqlite.Model.Bags.Distinct

set_option doc.verso true

/-!
# DISTINCT as a step that chooses

{lit}`Step.distinct same` is DISTINCT under the class relation {lit}`same`: its choice is an
arrangement of the rows ({name}`Belay.Sqlite.Model.Certificates.Step.arrange`), and its run keeps
the first row of each class in that arrangement
({name}`Belay.Sqlite.Model.Bags.Bag.firstOfEach`). Its meaning is
{name}`Belay.Sqlite.Model.Bags.Bag.distinct` by definition, so the step is lawful for each
relation {lit}`same`. {lit}`Step.distinctOr` is the step of a block with an optional DISTINCT: its
choice is an optional arrangement, in which {lit}`none` stands for the rows as they are, and
without DISTINCT it keeps all rows ({lit}`Step.keepAll`). The certainty test
({lit}`CertaintyTest.distinct`) is true when each class has one distinct row
({lit}`Step.classesSingle`).
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

variable {α : Type}

namespace Step

/-- The step that keeps all rows: a block without DISTINCT. It does not choose. -/
def keepAll : Step (List α) Unit (List α) (Bag α) (Bag α) := det Bag.ofList Bag.ofList pure id

/-- The step that keeps all rows is lawful: for each list, its one choice is valid, and the
meaning permits only the bag of the list, which the run, the list itself, shows.
Proof sketch: {name}`lawful_det` with the identity run; the meaning is {lit}`pure` of the bag of
the list by definition. -/
theorem lawful_keepAll : (keepAll : Step (List α) _ _ _ _).Lawful :=
  (lawful_det ..).mpr fun _ => rfl

variable [BEq α]

/-- DISTINCT under the class relation {lit}`same`: an arrangement of the rows, then the first row
of each class in it ({name}`Bag.firstOfEach`). The meaning is {name}`Bag.distinct`
({lit}`distinct_meaning`). Without a collation, use {lit}`(· == ·)`. -/
def distinct (same : α → α → Bool) : Step (List α) (List α) (List α) (Bag α) (Bag α) :=
  arrange.mapOut (Bag.firstOfEach same) Bag.ofList fun l => Bag.ofList (Bag.firstOfEach same l)

/-- For each relation {lit}`same`: the meaning of the DISTINCT step is {name}`Bag.distinct`
under {lit}`same`. -/
theorem distinct_meaning (same : α → α → Bool) :
    (distinct same).meaning = Bag.distinct same := rfl

/-- For each row type whose Boolean equality agrees with equality ({name}`LawfulBEq`) and each
relation {lit}`same`: the DISTINCT step is lawful. For each list {lit}`l`, DISTINCT on the bag of
{lit}`l` permits a bag exactly when it is the bag of the first rows of each class in some
permutation of {lit}`l`. The law needs nothing from {lit}`same`.
Proof sketch: {name}`lawful_mapOut` of {name}`lawful_arrange`; the run and the result take the
first rows of the same arrangement. -/
theorem lawful_distinct [LawfulBEq α] (same : α → α → Bool) : (distinct same).Lawful :=
  lawful_mapOut lawful_arrange fun _ => rfl

/-- The step of an optional DISTINCT: DISTINCT under {lit}`same` for {lit}`some same`, and
{name}`keepAll` for {lit}`none`. The choice is an optional arrangement of the rows: {lit}`none`
stands for the rows as they are, and the default choice is {lit}`none`. Without DISTINCT, each
choice runs as the one choice of {name}`keepAll`. -/
def distinctOr : Option (α → α → Bool) → Step (List α) (Option (List α)) (List α) (Bag α) (Bag α)
  | some same => (distinct same).transport (fun l arranged => arranged.getD l) fun _ _ => none
  | none => keepAll.transport (fun _ _ => ()) fun _ _ => none

/-- For each row type whose Boolean equality agrees with equality ({name}`LawfulBEq`) and each
optional relation {lit}`same?`: the step of an optional DISTINCT is lawful.
Proof sketch: with DISTINCT, a valid arrangement {lit}`c` is the choice {lit}`some c`, and
{lit}`none` stands for the input, which is valid ({name}`lawful_transport_iff`). Without DISTINCT,
{name}`lawful_transport`: each choice stands for the one choice. -/
theorem lawful_distinctOr [LawfulBEq α] : ∀ same? : Option (α → α → Bool),
    (distinctOr same?).Lawful
  | some same => (lawful_transport_iff (lawful_distinct same)
      (fun (l : List α) (arranged : Option (List α)) => arranged.getD l) fun _ _ => none).mpr
      ⟨fun _ c v => ⟨some c, v, rfl⟩, (lawful_distinct same).valid_default⟩
  | none => lawful_transport (into := fun _ _ => ()) (back := fun _ _ => none) lawful_keepAll
      fun _ _ _ => rfl

/-- For each optional relation {lit}`same?`, list {lit}`l` and optional arrangement
{lit}`arranged`: the run of the step of an optional DISTINCT is the first row of each class of
{lit}`arranged` (or of {lit}`l` for {lit}`none`) with DISTINCT, and {lit}`l` without it. -/
theorem distinctOr_stepWith (same? : Option (α → α → Bool)) (l : List α)
    (arranged : Option (List α)) : (distinctOr same?).stepWith l arranged =
      match same? with
      | some same => Bag.firstOfEach same (arranged.getD l)
      | none => l := by
  cases same? <;> rfl

/-- For each row type whose Boolean equality agrees with equality ({name}`LawfulBEq`), optional
relation {lit}`same?`, list {lit}`l` and optional arrangement {lit}`arranged`: the choice is valid
on {lit}`l` if and only if there is no DISTINCT, or each arrangement in {lit}`arranged` is a
permutation of {lit}`l`.
Proof sketch: split on both options; the validity of an arrangement is {name}`List.isPerm`,
which is a permutation ({name}`List.isPerm_iff`). -/
theorem distinctOr_valid_iff [LawfulBEq α] (same? : Option (α → α → Bool)) (l : List α)
    (arranged : Option (List α)) : (distinctOr same?).valid l arranged = true ↔
      same? = none ∨ ∀ a ∈ arranged, a.Perm l := by
  cases same? <;> cases arranged <;>
    simp [distinctOr, transport, distinct, mapOut, arrange, keepAll, det, List.isPerm_iff]

end Step

/-- Whether each class of the rows of {lit}`l` under {lit}`same` has one distinct row: for all
rows {lit}`a` and {lit}`b` of {lit}`l`, {lit}`same a b` is {lit}`a == b`. The test compares whole
rows. -/
def Step.classesSingle [BEq α] (same : α → α → Bool) (l : List α) : Bool :=
  l.all fun a => l.all fun b => same a b == (a == b)

/-- For each Boolean equality that agrees with equality ({name}`LawfulBEq`), reflexive relation
{lit}`same` and list {lit}`l`: the test {name}`Step.classesSingle` is true on {lit}`l` exactly
when each two rows of {lit}`l` that {lit}`same` relates are equal.
Proof sketch: a related pair must be equal; an unrelated pair is not equal, because
{lit}`same` relates each row to itself. -/
theorem Step.classesSingle_iff [BEq α] [LawfulBEq α] {same : α → α → Bool}
    (refl : ∀ a, same a a = true) (l : List α) :
    Step.classesSingle same l = true ↔ ∀ a ∈ l, ∀ b ∈ l, same a b = true → a = b := by
  simp only [Step.classesSingle, List.all_eq_true, beq_iff_eq]
  constructor
  · intro all a inA b inB related
    exact beq_iff_eq.mp ((all a inA b inB).symm.trans related)
  · intro all a inA b inB
    by_cases related : same a b = true
    · rw [related, all a inA b inB related, beq_self_eq_true]
    · have different : a ≠ b := fun equal => related (equal ▸ refl a)
      simp [related, different]

/-- The certainty test of DISTINCT: true on a list whose classes each have one distinct row
({name}`Step.classesSingle`). Then each arrangement keeps the same rows. -/
def CertaintyTest.distinct [BEq α] [LawfulBEq α] (same : α → α → Bool) :
    CertaintyTest (Step.distinct same) where
  test := Step.classesSingle same
  same_result l ht c₁ c₂ v₁ v₂ := by
    have identifies : ∀ x ∈ Bag.ofList l, ∀ y ∈ Bag.ofList l, same x y = true ↔ x = y := by
      intro x hx y hy
      have h := List.all_eq_true.mp (List.all_eq_true.mp ht x (Bag.mem_ofList.mp hx)) y
        (Bag.mem_ofList.mp hy)
      rw [beq_iff_eq] at h
      rw [h, beq_iff_eq]
    obtain ⟨r, hr⟩ := Bag.distinct_deterministic same (Bag.ofList l) identifies
    have s₁ := (Step.lawful_distinct same).sound v₁
    have s₂ := (Step.lawful_distinct same).sound v₂
    rw [show (Step.distinct same).meaning ((Step.distinct same).form l) =
      Bag.distinct same (Bag.ofList l) from rfl, hr, ND.pure_apply] at s₁ s₂
    exact s₁.trans s₂.symm

/-- The certainty test of the step of an optional DISTINCT: {name}`CertaintyTest.distinct` with
DISTINCT, and true on each input without it. -/
def CertaintyTest.distinctOr [BEq α] [LawfulBEq α] :
    ∀ same? : Option (α → α → Bool), CertaintyTest (Step.distinctOr same?)
  | some same => (CertaintyTest.distinct same).transport
      (fun (l : List α) (arranged : Option (List α)) => arranged.getD l) fun _ _ => none
  | none => (CertaintyTest.det Bag.ofList Bag.ofList pure id).transport (fun _ _ => ())
      fun _ _ => none

end Belay.Sqlite.Model.Certificates
