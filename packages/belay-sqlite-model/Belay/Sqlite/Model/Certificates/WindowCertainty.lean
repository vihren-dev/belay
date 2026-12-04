import Belay.Sqlite.Model.Certificates.WindowStep

set_option doc.verso true

/-!
# The certainty test of OFFSET and LIMIT

The window step ({name}`Belay.Sqlite.Model.Certificates.Step.window`) chooses only in a tie group
that it cuts: a kept group is a bag, and a skipped group is gone. So the window has one result
when each group that it cuts has equal rows ({name}`Belay.Sqlite.Model.Certificates.Step.allEqual`).
{lit}`Step.windowCertain` decides this along the groups, as
{name}`Belay.Sqlite.Model.Bags.Ranked.windowLists` walks them. For example, without OFFSET and
LIMIT, no group is cut.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Step
variable {α : Type} [BEq α]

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
    simp only [Ranked.windowLists, p₁.length_eq, p₂.length_eq]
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

end Step

/-- The certainty test of the window step: true on tie groups whose cut groups have equal rows
({name}`Step.windowCertain`). Then each arrangement of the groups shows the same result. -/
def CertaintyTest.window {α : Type} [BEq α] [LawfulBEq α] (skip : Nat) (keep : Option Nat) :
    CertaintyTest (Step.window (α := α) skip keep) where
  test := Step.windowCertain skip keep
  same_result gs ht cs₁ cs₂ v₁ v₂ :=
    Step.windowLists_same skip keep gs cs₁ cs₂ ht ((Step.validEach_arrange_iff gs cs₁).mp v₁)
      ((Step.validEach_arrange_iff gs cs₂).mp v₂)

end Belay.Sqlite.Model.Certificates
