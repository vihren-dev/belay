module

public import Belay.Sqlite.Model.Execution.Dispatch.RowComponents
public import Belay.Sqlite.Model.Execution.Dispatch.RowSearch
public import Belay.Core.Symbolic
public import Belay.Sqlite.Model.Bags.AssignmentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import Belay.Sqlite.Model.Bags.OrderLaws

public section

set_option doc.verso true

/-! Reconstruction preserves whole joint assignments and rejects stale images. -/

namespace Belay.Sqlite.Model

namespace LayoutAssignment

/-- Two successful lookups at the same address in permutations of the
same disjoint assignment return the same replacement. Proof sketch:
uniqueness of the mapped addresses forces the matching changes to agree. -/
theorem lookup_perm {xs ys : LayoutAssignment} (perm : xs.Perm ys)
    (unique : (xs.map (·.location.address)).Nodup) : lookup xs = lookup ys := by
  funext image name
  let p := fun x : LayoutChange => x.location.matchesTable image name
  have same : xs.find? p = ys.find? p := by
    cases hx : xs.find? p with
    | none =>
      exact (List.find?_eq_none.mpr fun x h =>
        List.find?_eq_none.mp hx x (perm.mem_iff.mpr h)).symm
    | some x =>
      have mx := List.mem_of_find?_eq_some hx
      have px := List.find?_some hx
      cases hy : ys.find? p with
      | none => exact False.elim (List.find?_eq_none.mp hy x (perm.mem_iff.mp mx) px)
      | some y =>
        have my := perm.mem_iff.mpr (List.mem_of_find?_eq_some hy)
        have py := List.find?_some hy
        simp [p, RowLocation.matchesTable] at px py
        rw [List.Nodup, List.pairwise_map] at unique
        let r := fun a b : LayoutChange => a.location.address = b.location.address → a = b
        have inj : xs.Pairwise r := unique.imp fun {_ _} h e => False.elim (h e)
        have rev : xs.Pairwise (flip r) := unique.imp fun {_ _} h e => False.elim (h e.symm)
        exact congrArg some (List.Pairwise.forall_of_forall_of_flip
          (fun _ _ _ => rfl) inj rev mx my (px.trans py.symm))
  exact congrArg (Option.map LayoutChange.after) same

/-- Reordering a set of replacements preserves the complete result,
including refusal on stale or overlapping changes. Proof sketch: validity
depends only on membership and multiplicity. Installation uses the same
lookup function on both sides. -/
theorem rebuild_perm {xs ys : LayoutAssignment} (perm : xs.Perm ys) (s : SqliteSystem) :
    rebuild xs s = rebuild ys s := by
  unfold rebuild
  have keys := (perm.map (·.location.address)).nodup_iff
  simp only [← keys, ← perm.all_eq]
  split
  · rename_i h
    rw [lookup_perm perm h.1]
  · rfl

end LayoutAssignment

namespace SqliteComponent

/-- A permutation changes the order of the residual occurrences only.
A finite component chooses exactly one entire joint alternative. -/
def Permits : SqliteComponent → LayoutAssignment → Prop
  | .permutation g, layout =>
    ∃ values, values.Perm g.assignment.pool ∧ layout = g.layout values
  | .alternatives xs, layout => layout ∈ xs

/-- Every sample belongs to the component. No existence claim is made
if sampling fails. Proof sketch: use the identity permutation or the head. -/
theorem sample_mem (c : SqliteComponent) {a : LayoutAssignment} (ok : c.sample = some a) :
    c.Permits a := by
  cases c with
  | permutation g => exact ⟨_, List.Perm.refl _, (Option.some.inj ok).symm⟩
  | alternatives xs =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp [sample] at ok
      simp [Permits, ok]

/-- Every completed listing contains precisely the permitted assignments.
A refused listing establishes neither inclusion. Proof sketch: characterize
permutation membership before mapping each order to a physical change. -/
theorem listWithin_iff (c : SqliteComponent) (n : Nat) {xs : List LayoutAssignment}
    (ok : c.listWithin n = some xs) (a : LayoutAssignment) : a ∈ xs ↔ c.Permits a := by
  cases c with
  | permutation g =>
    simp only [listWithin] at ok
    split at ok
    · split at ok
      · rename_i done
        cases ok
        simp [Permits, List.mem_eraseDups, Bags.collectOrders_iff _ _ _ done, eq_comm]
      · contradiction
    · contradiction
  | alternatives ys =>
    simp only [listWithin] at ok
    split at ok
    · cases ok
      rfl
    · contradiction

/-- Whenever validation returns a decision, it accepts exactly the
permitted patches. Proof sketch: use the exact finite listing. -/
theorem tryValidate_iff (c : SqliteComponent) (budget : Nat) (a : LayoutAssignment)
    {answer : Bool} (ok : c.tryValidate budget a = some answer) :
    answer = true ↔ c.Permits a := by
  cases h : c.listWithin budget with
  | none => simp [tryValidate, h] at ok
  | some xs =>
    simp [tryValidate, h] at ok
    simp [← ok, c.listWithin_iff budget h]

/-- Every successful restriction gives exactly the permitted assignments
that pass the evidence test. Proof sketch: characterize filter membership
and apply the listing equivalence. -/
theorem tryRestrict_iff (c : SqliteComponent) (budget : Nat) (accept : LayoutAssignment → Bool)
    {xs : List LayoutAssignment} (ok : c.tryRestrict budget accept = some xs) (a : LayoutAssignment) :
    a ∈ xs ↔ c.Permits a ∧ accept a = true := by
  obtain ⟨ys, listed, rfl⟩ := Option.map_eq_some_iff.mp ok
  simp [c.listWithin_iff budget listed]

/-- An observation and a residual patch occur together in a successful
listing exactly when the patch is permitted and produces that observation.
Proof sketch: the second projection determines the original patch. -/
theorem tryObserve_iff {α : Type} (c : SqliteComponent) (budget : Nat) (view : LayoutAssignment → α)
    {xs : List (α × LayoutAssignment)} (ok : c.tryObserve budget view = some xs)
    (value : α) (a : LayoutAssignment) :
    (value, a) ∈ xs ↔ c.Permits a ∧ view a = value := by
  obtain ⟨ys, listed, rfl⟩ := Option.map_eq_some_iff.mp ok
  simp [List.mem_map, c.listWithin_iff budget listed]

/-- Every successful transformation contains exactly the images of the
permitted assignments. Proof sketch: substitute the listing equivalence
in the existential description of map membership. -/
theorem tryTransform_iff (c : SqliteComponent) (budget : Nat)
    (edit : LayoutAssignment → LayoutAssignment) {xs : List LayoutAssignment}
    (ok : c.tryTransform budget edit = some xs) (a : LayoutAssignment) :
    a ∈ xs ↔ ∃ b, c.Permits b ∧ edit b = a := by
  obtain ⟨ys, listed, rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [List.mem_map, c.listWithin_iff budget listed]

end SqliteComponent

namespace LayoutAssignment

/-- A joint assignment selects one permitted layout per component,
concatenating whole layouts to preserve correlations inside each. -/
def Realizes : List SqliteComponent → LayoutAssignment → Prop
  | [], a => a = []
  | c :: cs, a => ∃ x y, c.Permits x ∧ Realizes cs y ∧ a = x ++ y

/-- Successful expansion lists exactly the combinations of the component
domains. Failure makes no assertion. Proof sketch: induct over the
factors. Split membership in the flat map at the first whole layout. -/
theorem combinations_iff (cs : List SqliteComponent) (budget : Nat)
    {xs : List LayoutAssignment} (ok : combinations cs budget = some xs)
    (a : LayoutAssignment) : a ∈ xs ↔ Realizes cs a := by
  induction cs generalizing budget xs a with
  | nil =>
    simp [combinations] at ok
    simp [← ok.2, Realizes]
  | cons c cs ih =>
    cases h : c.listWithin budget with
    | none => simp [combinations, h] at ok
    | some choices =>
      cases t : combinations cs (budget / choices.length) with
      | none => simp [combinations, h, t] at ok
      | some rest =>
        by_cases nonempty : choices = []
        · simp [nonempty] at h
          rw [combinations, h] at ok
          contradiction
        simp [combinations, h, t, guard, nonempty] at ok
        rw [← ok]
        simp only [List.mem_flatMap, List.mem_map, c.listWithin_iff _ h,
          ih _ t, Realizes]
        grind

end LayoutAssignment

namespace LayoutAssignment

/-- After a successful traversal each listed system comes from one
assignment and every assignment contributes its own successor.
Proof sketch: peel off the first successful reconstruction. -/
private theorem traversal (s : SqliteSystem) (xs : List LayoutAssignment)
    {ys : List SqliteSystem} (ok : xs.mapM (·.rebuild s) = some ys) (t : SqliteSystem) :
    t ∈ ys ↔ ∃ x ∈ xs, x.rebuild s = some t := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases hx : x.rebuild s with
    | none => simp [hx] at ok
    | some a =>
      cases ht : xs.mapM (·.rebuild s) with
      | none => simp [hx, ht] at ok
      | some rest =>
        rw [hx, ht] at ok
        change some (a :: rest) = some ys at ok
        cases ok
        simp [ih ht, or_and_right, exists_or, hx, eq_comm]

/-- Every system in a successful expansion is obtained by reconstructing
one permitted joint assignment. Conversely every such reconstruction
belongs to the result. A refusal makes no assurance. Proof sketch: use
the traversal law and replace listing membership with its domain. -/
theorem expand_iff (cs : List SqliteComponent) (s : SqliteSystem) (budget : Nat)
    {ys : List SqliteSystem} (ok : expand cs s budget = some ys) (t : SqliteSystem) :
    t ∈ ys ↔ ∃ x, Realizes cs x ∧ x.rebuild s = some t := by
  unfold expand at ok
  cases h : combinations cs budget with
  | none => simp [h] at ok
  | some xs =>
    rw [h] at ok
    change xs.mapM (·.rebuild s) = some ys at ok
    simp only [traversal s xs ok, combinations_iff cs budget h]

end LayoutAssignment

namespace SqliteComponent

/-- A valid permutation has matching pool and slot lengths, distinct
physical keys and at least one location. An empty list of alternatives
is invalid. The first assignment must be nonempty and leave all its
rows unchanged. Each remaining assignment must have the same multiset
of address and prior row pairs as the first. LayoutAssignment.WellFormed
checks distinct addresses and compares the sample with stored rows. -/
def Valid : SqliteComponent → Prop
  | .permutation g => g.assignment.Valid ∧ g.locations ≠ []
  | .alternatives [] => False
  | .alternatives (first :: rest) =>
    first ≠ [] ∧ (∀ x ∈ first, x.after = x.before) ∧
    ∀ a ∈ rest, (a.map (fun x => (x.location.address, x.before))).Perm
      (first.map fun x => (x.location.address, x.before))

end SqliteComponent

namespace LayoutAssignment

/-- Select the default layout of each component in the given order.
For example, the empty product chooses the empty patch. -/
def sample : List SqliteComponent → Option LayoutAssignment
  | [] => some []
  | c :: cs => do return (← c.sample) ++ (← sample cs)

/-- Every component is valid. A combined sample exists with no repeated
address. Each sampled change reads exactly its expected prior rows
from the system and leaves those rows unchanged.
This does not prove that the SQL history permits independent choices. -/
def WellFormed (cs : List SqliteComponent) (s : SqliteSystem) : Prop :=
  (∀ c ∈ cs, c.Valid) ∧ ∃ a, sample cs = some a ∧
    (a.map (·.location.address)).Nodup ∧
    ∀ x ∈ a, x.location.read s = some x.before ∧ x.before = x.after

/-- Each selected sample is a legal product choice. No assertion follows
on refusal. Proof sketch: combine each head sample with the suffix sample. -/
theorem sample_realizes {cs : List SqliteComponent} {a : LayoutAssignment}
    (ok : sample cs = some a) : Realizes cs a := by
  induction cs generalizing a with
  | nil => simp [sample] at ok; exact ok
  | cons c cs ih =>
    cases h : c.sample with
    | none => simp [sample, h] at ok
    | some x =>
      cases t : sample cs with
      | none => simp [sample, h, t] at ok
      | some y =>
        simp [sample, h, t] at ok
        exact ⟨x, y, c.sample_mem h, ih t, ok.symm⟩

/-- Every well-formed candidate admits its witness as a reconstruction.
Proof sketch: select the component samples. Disjoint ownership and the
checked old rows pass both guards, and the sample makes no edits. -/
theorem witness_mem {cs : List SqliteComponent} {s : SqliteSystem} (valid : WellFormed cs s) :
    ∃ a, Realizes cs a ∧ rebuild a s = some s := by
  obtain ⟨_, a, chosen, unique, rows⟩ := valid
  refine ⟨a, sample_realizes chosen, ?_⟩
  have found : a.all (fun x => x.location.read s == some x.before) :=
    List.all_eq_true.mpr fun x hx => by simp [(rows x hx).1]
  have equal : a.all (fun x => x.before == x.after) :=
    List.all_eq_true.mpr fun x hx => by simp [(rows x hx).2]
  simp [rebuild, found, unique, equal]

end LayoutAssignment

namespace RowCandidate

/-- Add one permitted layout to a prefix. A finite alternative contributes
every location together. Use the empty prefix to start reconstruction. -/
private def choose (c : SqliteComponent) (prior : LayoutAssignment) : ND LayoutAssignment :=
  fun result => ∃ a, c.Permits a ∧ result = prior ++ a

/-- For every prefix and every list of components the generic product
returns exactly the prefix followed by a joint assignment. Proof sketch:
induct over the components and reassociate concatenation. -/
private theorem choices (cs : List SqliteComponent) (prior a : LayoutAssignment) :
    Core.Symbolic.product choose cs prior a ↔
      ∃ rest, LayoutAssignment.Realizes cs rest ∧ a = prior ++ rest := by
  induction cs generalizing prior with
  | nil => simp [Core.Symbolic.product, LayoutAssignment.Realizes]
  | cons c cs ih =>
    rw [Core.Symbolic.product, ND.bind_apply]
    simp only [ih, LayoutAssignment.Realizes, choose]
    constructor
    · rintro ⟨_, ⟨x, hit, rfl⟩, y, later, rfl⟩
      exact ⟨x ++ y, ⟨x, y, hit, later, rfl⟩, List.append_assoc ..⟩
    · rintro ⟨_, ⟨x, y, hit, later, rfl⟩, rfl⟩
      exact ⟨prior ++ x, ⟨x, hit, rfl⟩, y, later, (List.append_assoc ..).symm⟩

/-- Interpret the complete component product over the witness. For
example, two separate three-row permutations admit 36 combinations.
Use the empty component list for one state. -/
def representation : Core.Representation RowCandidate SqliteSystem :=
  ⟨fun c s => ∃ a, Core.Symbolic.product choose c.components [] a ∧
    LayoutAssignment.rebuild a c.system = some s⟩

/-- A well-formed candidate represents its witness. Proof sketch:
use the default layout of each component in the generic product. -/
theorem witness_mem (c : RowCandidate)
    (valid : LayoutAssignment.WellFormed c.components c.system) :
    representation.γ c c.system := by
  obtain ⟨a, allowed, same⟩ := LayoutAssignment.witness_mem valid
  exact ⟨a, (choices ..).mpr ⟨a, allowed, by simp⟩, same⟩

/-- A successful expansion contains a system exactly when the candidate
represents that system. A refusal says nothing. Proof sketch: specialize
the product characterization to the empty prefix and apply the listing law. -/
theorem expand_iff (c : RowCandidate) (budget : Nat) {xs : List SqliteSystem}
    (ok : LayoutAssignment.expand c.components c.system budget = some xs) (s : SqliteSystem) :
    s ∈ xs ↔ representation.γ c s := by
  rw [LayoutAssignment.expand_iff _ _ _ ok]
  simp [representation, choices]

end RowCandidate
end Belay.Sqlite.Model
