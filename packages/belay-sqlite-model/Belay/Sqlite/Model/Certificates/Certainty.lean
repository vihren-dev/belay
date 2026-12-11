import Belay.Sqlite.Model.Bags.WindowListsLaws

set_option doc.verso true

/-! Certainty decisions for equality classes and windows over tie groups. -/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

variable {α : Type} [BEq α]

/-- Whether all members of a list are equal: then each arrangement of the list is the list. -/
def allEqual : List α → Bool
  | [] => true
  | a :: rest => rest.all (· == a)

/-- For each row type whose Boolean equality agrees with equality ({name}`LawfulBEq`), each list
{lit}`l` whose members are all equal under it ({name}`allEqual`) and each permutation {lit}`c` of
{lit}`l`: {lit}`c` is {lit}`l`.
Proof sketch: each member of {lit}`c` is a member of {lit}`l`, so both lists are the same number of
copies of the first member of {lit}`l` ({name}`List.eq_replicate_iff`). -/
theorem eq_of_perm_of_allEqual [LawfulBEq α] {l c : List α} (h : allEqual l = true)
    (p : c.Perm l) : c = l := by
  match l, h with
  | [], _ => exact List.Perm.nil_eq p.symm |>.symm
  | a :: rest, h =>
    have same : ∀ b ∈ a :: rest, b = a := fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · simpa using List.all_eq_true.mp h b hb
    exact (List.eq_replicate_iff.mpr ⟨p.length_eq, fun b hb => same b (p.mem_iff.mp hb)⟩).trans
      (List.eq_replicate_iff.mpr ⟨rfl, same⟩).symm

/-- Whether each class of the rows of {lit}`l` under {lit}`same` has one distinct row: for all
rows {lit}`a` and {lit}`b` of {lit}`l`, {lit}`same a b` is {lit}`a == b`. The test compares whole
rows. -/
def classesSingle (same : α → α → Bool) (l : List α) : Bool :=
  l.all fun a => l.all fun b => same a b == (a == b)

/-- For each Boolean equality that agrees with equality ({name}`LawfulBEq`), reflexive relation
{lit}`same` and list {lit}`l`: the test {name}`classesSingle` is true on {lit}`l` exactly
when each two rows of {lit}`l` that {lit}`same` relates are equal.
Proof sketch: a related pair must be equal; an unrelated pair is not equal, because
{lit}`same` relates each row to itself. -/
theorem classesSingle_iff [LawfulBEq α] {same : α → α → Bool}
    (refl : ∀ a, same a a = true) (l : List α) :
    classesSingle same l = true ↔ ∀ a ∈ l, ∀ b ∈ l, same a b = true → a = b := by
  simp only [classesSingle, List.all_eq_true, beq_iff_eq]
  constructor
  · intro all a inA b inB related
    exact beq_iff_eq.mp ((all a inA b inB).symm.trans related)
  · intro all a inA b inB
    by_cases related : same a b = true
    · rw [related, all a inA b inB related, beq_self_eq_true]
    · have different : a ≠ b := fun equal => related (equal ▸ refl a)
      simp [related, different]

/-- Whether OFFSET {lit}`skip` and LIMIT {lit}`keep` give one result over the tie groups
{lit}`gs`: each group that the window cuts has equal rows ({name}`allEqual`). A group with at most
{lit}`skip` rows is skipped. Without a limit, the first group with more rows is cut when
{lit}`skip` is not zero, and the later groups are kept. With a limit, a group is cut when
{lit}`skip` is not zero or the group has more rows than the limit; LIMIT 0 keeps no group. -/
def windowCertain : Nat → Option Nat → List (List α) → Bool
  | _, _, [] => true
  | skip, keep, g :: gs =>
    if g.length ≤ skip then windowCertain (skip - g.length) keep gs
    else match keep with
      | none => skip == 0 || allEqual g
      | some 0 => true
      | some (n + 1) => ((skip == 0 && g.length ≤ n + 1) || allEqual g) &&
          windowCertain 0 (some (n + 1 - min (n + 1) (g.length - skip))) gs

variable [LawfulBEq α]

/-- For each row type whose Boolean equality agrees with equality, all lists {lit}`c₁`,
{lit}`c₂` and {lit}`g` such that {lit}`c₁` and {lit}`c₂` are permutations of {lit}`g`, each
function {lit}`cut` of lists, and each condition {lit}`whole` such that, when it holds,
{lit}`cut` keeps each permutation of {lit}`g` whole: if {lit}`whole` holds or the rows of
{lit}`g` are all equal, then the cuts of {lit}`c₁` and {lit}`c₂` have the same bag.
Proof sketch: whole lists have the bag of {lit}`g`; equal rows give {lit}`c₁ = g = c₂`
({name}`eq_of_perm_of_allEqual`). -/
private theorem cut_same {c₁ c₂ g : List α} (p₁ : c₁.Perm g) (p₂ : c₂.Perm g)
    (cut : List α → List α) (whole : Prop) (keeps : whole → ∀ c, c.Perm g → cut c = c)
    (h : whole ∨ allEqual g = true) : Bag.ofList (cut c₁) = Bag.ofList (cut c₂) := by
  rcases h with w | e
  · rw [keeps w c₁ p₁, keeps w c₂ p₂]
    exact Bag.ofList_eq_iff.mpr (p₁.trans p₂.symm)
  · rw [eq_of_perm_of_allEqual e p₁, eq_of_perm_of_allEqual e p₂]

/-- For each row type whose Boolean equality agrees with equality, window, and lists
{lit}`gs`, {lit}`cs₁` and {lit}`cs₂` such that {name}`windowCertain` is true on {lit}`gs` and
{lit}`cs₁` and {lit}`cs₂` are each one arrangement of each group of {lit}`gs`, in order: the
windows of {lit}`cs₁` and {lit}`cs₂` have the same groups as bags.
Proof sketch: induction on {lit}`gs`, by the cases of {name}`Ranked.windowLists`. A skipped group
goes to the next group. A kept group is the same bag in both arrangements; a cut group has
equal rows, so both arrangements are the group ({name}`cut_same`). -/
theorem windowLists_same : ∀ (skip : Nat) (keep : Option Nat) (gs cs₁ cs₂ : List (List α)),
    windowCertain skip keep gs = true → cs₁.map Bag.ofList = gs.map Bag.ofList →
      cs₂.map Bag.ofList = gs.map Bag.ofList →
      (Ranked.windowLists skip keep cs₁).map Bag.ofList =
        (Ranked.windowLists skip keep cs₂).map Bag.ofList
  | _, _, [], [], [], _, _, _ => rfl
  | _, _, [], _ :: _, _, _, e, _ | _, _, [], _, _ :: _, _, _, e
  | _, _, _ :: _, [], _, _, e, _ | _, _, _ :: _, _, [], _, _, e => by simp at e
  | skip, keep, g :: gs, c₁ :: r₁, c₂ :: r₂, ht, e₁, e₂ => by
    simp only [List.map_cons, List.cons.injEq] at e₁ e₂
    have p₁ := Bag.ofList_eq_iff.mp e₁.1
    have p₂ := Bag.ofList_eq_iff.mp e₂.1
    have rest : r₁.map Bag.ofList = r₂.map Bag.ofList := e₁.2.trans e₂.2.symm
    simp only [Ranked.windowLists_cons, p₁.length_eq, p₂.length_eq]
    simp only [windowCertain] at ht
    split
    · rename_i short
      simp only [short, ↓reduceIte] at ht
      exact windowLists_same _ keep gs r₁ r₂ ht e₁.2 e₂.2
    · rename_i long
      simp only [long, ↓reduceIte] at ht
      match keep, ht with
      | none, ht =>
        simp only [List.map_cons, List.cons.injEq, rest, and_true]
        refine cut_same p₁ p₂ (List.drop skip) (skip = 0) (fun z c _ => by simp [z]) ?_
        simpa using ht
      | some 0, _ => rfl
      | some (n + 1), ht =>
        simp only [Bool.and_eq_true] at ht
        simp only [List.map_cons, List.cons.injEq]
        refine ⟨cut_same p₁ p₂ (fun c => (c.drop skip).take (min (n + 1) (g.length - skip)))
          (skip = 0 ∧ g.length ≤ n + 1) (fun ⟨z, le⟩ c pc => ?_) ?_,
          windowLists_same 0 _ gs r₁ r₂ ht.2 e₁.2 e₂.2⟩
        · rw [z, List.drop_zero, List.take_of_length_le (by rw [pc.length_eq]; omega)]
        · simpa using ht.1

/-- If the window certainty test passes, the window permits exactly the groups of the
input-order sample. Every arrangement gives the same group bags by {name}`windowLists_same`.
The original lists supply one such arrangement. -/
theorem window_of_certain (skip : Nat) (keep : Option Nat) (gs : List (List α))
    (certain : windowCertain skip keep gs = true) :
    Ranked.window skip keep (gs.map Bag.ofList) =
      pure ((Ranked.windowLists skip keep gs).map Bag.ofList) := by
  refine ND.ext fun w => ⟨?_, ?_⟩
  · intro allowed
    obtain ⟨cs, same, rfl⟩ := (Ranked.window_iff ..).mp allowed
    exact windowLists_same _ _ gs cs gs certain same rfl
  · rintro rfl
    exact (Ranked.window_iff ..).mpr ⟨gs, rfl, rfl⟩

end Belay.Sqlite.Model.Certificates
