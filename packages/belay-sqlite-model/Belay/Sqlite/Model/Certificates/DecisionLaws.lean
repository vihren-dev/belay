module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Certificates.Exec
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.WindowResultsLaws
import all Belay.Sqlite.Model.Certificates.Exec

public section

set_option doc.verso true

/-! These laws justify certainty decisions. Keeping the proofs here lets the classifier import only the decisions. -/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

variable {α : Type} [BEq α]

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

/-- For each row type whose Boolean equality agrees with equality ({name}`LawfulBEq`),
for every offset, optional limit and list of tie groups for which {name}`windowCertain`
returns true, {name}`Ranked.window` permits exactly the group bags that {name}`Ranked.windowLists`
produces in input order. Proof sketch: {name}`windowLists_same` identifies each permitted
arrangement with this result. The input lists witness permission in the reverse direction. -/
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

/-! What the result of a bounded certificate search guarantees about the candidates. -/

variable {C : Type}

/-- For each check, limit, list of candidates {lit}`cs` and candidate {lit}`c`: if the search finds
{lit}`c`, then {lit}`c` is a member of {lit}`cs` and passes the check.
Proof sketch: induction on the candidates. -/
theorem search_found (check : C → Bool) :
    ∀ (limit : Nat) (cs : List C) {c : C}, search check limit cs = .found c →
      c ∈ cs ∧ check c = true
  | _, [], _, h => by simp [search] at h
  | 0, _ :: _, _, h => by cases h
  | limit + 1, d :: cs, c, h => by
    simp only [search] at h
    split at h
    · cases h
      exact ⟨List.mem_cons_self .., by assumption⟩
    · obtain ⟨m, p⟩ := search_found check limit cs h
      exact ⟨List.mem_cons_of_mem _ m, p⟩

/-- For each check, limit and list of candidates {lit}`cs`: if the search tried each candidate and
none passed, then no member of {lit}`cs` passes the check.
Proof sketch: induction on the candidates. -/
theorem search_exhausted (check : C → Bool) :
    ∀ (limit : Nat) (cs : List C), search check limit cs = .exhausted →
      ∀ c ∈ cs, check c = false
  | _, [], _, _, m => by cases m
  | 0, _ :: _, h, _, _ => by cases h
  | limit + 1, d :: cs, h, c, m => by
    simp only [search] at h
    split at h
    · cases h
    · rcases List.mem_cons.mp m with rfl | m
      · simpa using ‹¬check c = true›
      · exact search_exhausted check limit cs h c m

/-- For each check, limit {lit}`limit` and list of candidates {lit}`cs`: if the search stopped at
its limit, then
- the limit is less than the number of candidates, and
- no candidate among the first {lit}`limit` of {lit}`cs` passes the check.

The candidates after the first {lit}`limit` are not checked, so nothing follows about them.
Proof sketch: induction on the candidates. -/
theorem search_stopped (check : C → Bool) :
    ∀ (limit : Nat) (cs : List C), search check limit cs = .stoppedAtLimit →
      limit < cs.length ∧ ∀ c ∈ cs.take limit, check c = false
  | _, [], h => by simp [search] at h
  | 0, _ :: _, _ => ⟨Nat.zero_lt_succ _, fun _ m => by cases m⟩
  | limit + 1, d :: cs, h => by
    simp only [search] at h
    split at h
    · cases h
    · obtain ⟨lt, none⟩ := search_stopped check limit cs h
      refine ⟨Nat.succ_lt_succ lt, fun c m => ?_⟩
      rcases List.mem_cons.mp (by simpa using m) with rfl | m
      · simpa using ‹¬check c = true›
      · exact none c m

/-- For each check, limit {lit}`limit` and list of candidates {lit}`cs` with at most {lit}`limit`
members: the search does not stop at its limit.
Proof sketch: a search that stops at its limit has fewer checks than candidates
({name}`search_stopped`). -/
theorem search_ne_stopped (check : C → Bool) {limit : Nat} {cs : List C}
    (enough : cs.length ≤ limit) : search check limit cs ≠ .stoppedAtLimit :=
  fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (search_stopped check limit cs h).1 enough)

end Belay.Sqlite.Model.Certificates
