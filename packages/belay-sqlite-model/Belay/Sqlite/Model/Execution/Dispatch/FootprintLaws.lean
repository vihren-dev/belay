module

public import Belay.Sqlite.Model.Execution.Dispatch.Footprints
public import Belay.Core.Symbolic

public section

set_option doc.verso true

/-! Read requirements describe variable inputs. The caller separately
establishes that agreement determines the operation's observations. -/

namespace Belay.Sqlite.Model
namespace ReadRequirement

/-- For every read requirement and pair of systems, {name}`agrees`
returns true exactly when {name}`Agrees` holds.
Proof sketch: split missing images before applying the permutation test
for bags. The other cases use equality tests. -/
theorem agrees_iff (r : ReadRequirement) (s t : SqliteSystem) :
    r.agrees s t = true ↔ r.Agrees s t := by
  cases r with
  | bag loc =>
    simp only [agrees, Agrees]
    cases loc.read s <;> cases loc.read t <;> simp only [List.isPerm_iff]
    · exact ⟨fun _ => .none, fun _ => trivial⟩
    · constructor <;> intro h <;> cases h
    · constructor <;> intro h <;> cases h
    · exact ⟨fun h => .some h, fun h => by cases h; assumption⟩
  | layout | count | point => simp [agrees, Agrees]

/-- For every read requirement and system, {name}`Agrees` holds between
that system and itself. Proof sketch: split the requirements. For a bag,
split the optional image and use either two absent images or the
reflexive permutation. All other comparisons use equality. -/
theorem refl (r : ReadRequirement) (s : SqliteSystem) : r.Agrees s s := by
  cases r with
  | bag loc =>
    simp only [Agrees]
    cases loc.read s with
    | none => exact .none
    | some => exact .some (List.Perm.refl _)
  | layout | count | point => rfl

variable {s t : SqliteSystem} {loc : RowLocation}

/-- For every requirement and pair of systems, assume {name}`Agrees`
for {name}`ReadRequirement.layout` at the requirement's {name}`location`.
Then the systems agree on the requirement itself. If layout agreement
fails, there is no conclusion. Proof sketch: substitute the complete
optional image before comparing the data. -/
theorem layout_implies (r : ReadRequirement)
    (h : Agrees (.layout r.location) s t) : r.Agrees s t := by
  cases r with
  | layout => exact h
  | bag l =>
    change l.read s = l.read t at h
    change Agrees (.bag l) s t
    simp only [Agrees]
    rw [h]
    exact refl (.bag l) t
  | count l =>
    exact congrArg (Option.map List.length) (show l.read s = l.read t from h)
  | point l k =>
    exact congrArg (Option.map (atKey k)) (show l.read s = l.read t from h)

/-- For every location and pair of systems, {name}`Agrees` on
{name}`ReadRequirement.bag` implies agreement on {name}`ReadRequirement.count`
at that location. Without bag agreement there is no conclusion.
Proof sketch: absent images both give absent counts. Permutations of
present payloads preserve length. -/
theorem bag_count (h : Agrees (.bag loc) s t) : Agrees (.count loc) s t := by
  simp only [Agrees] at h ⊢
  generalize loc.read s = a, loc.read t = b at h ⊢
  cases h with
  | none => rfl
  | some perm => simpa using perm.length_eq

end ReadRequirement

namespace Footprint

variable {s t : SqliteSystem}

/-- For every footprint and system, {name}`Agrees` holds between that
system and itself. Proof sketch: each read of a known footprint satisfies
{name}`ReadRequirement.refl`. For {name}`Footprint.wholeSystem` use
reflexivity of equality. -/
theorem refl (f : Footprint) (s : SqliteSystem) : f.Agrees s s := by
  cases f with
  | known => exact fun r _ => r.refl s
  | wholeSystem => exact rfl

/-- For any two footprints and two systems, {name}`Agrees` on their
{name}`combine` result holds exactly when the systems agree on the first
footprint and on the second. Proof sketch: split membership in concatenated
read lists. Whole-system equality implies every local agreement by reflexivity. -/
theorem agrees_combine (f g : Footprint) :
    (f.combine g).Agrees s t ↔ f.Agrees s t ∧ g.Agrees s t := by
  cases f <;> cases g
  · simp [combine, Agrees, List.mem_append, or_imp, forall_and]
  · exact ⟨fun h => ⟨(show s = t from h) ▸ refl _ s, h⟩, And.right⟩
  · exact ⟨fun h => ⟨h, (show s = t from h) ▸ refl _ s⟩, And.left⟩
  · exact ⟨fun h => ⟨h, h⟩, And.left⟩

/-- For every two footprints and location, {name}`MayWrite` holds there
for their {name}`combine` result exactly when it holds for the first
footprint, the second or both. Proof sketch: split physical address
membership over the two lists. The whole system allows all locations. -/
theorem writes_combine (f g : Footprint) (loc : RowLocation) :
    (f.combine g).MayWrite loc ↔ f.MayWrite loc ∨ g.MayWrite loc := by
  cases f <;> cases g <;> simp [combine, MayWrite]

/-- For every footprint, witness, expected patch and pair of systems, if
{name}`Agrees` holds on the result of {name}`checked` at that witness and
patch, then it holds on the original footprint. There is no conclusion
if agreement on the checked result fails. Proof sketch: a successful
check preserves the footprint. A fallback requires equality of the systems. -/
theorem checked_agrees (f : Footprint) (w : SqliteSystem) (expected : LayoutAssignment)
    (h : (f.checked w expected).Agrees s t) : f.Agrees s t := by
  cases f with
  | wholeSystem => exact h
  | known =>
    simp only [checked] at h
    split at h
    · exact h
    · obtain rfl : s = t := h
      exact refl _ _

/-- For any footprint, witness, expected patch, read list and write list,
suppose {name}`checked` returns {name}`Footprint.known` with exactly those
lists. The following four properties hold.
* Every read's {name}`ReadRequirement.location` has a present
  {name}`RowLocation.read` result in the witness.
* Every listed write location has a present result in that witness.
* The patch locations have pairwise distinct {name}`RowLocation.address` values.
* For every change in the patch, reading its location in the witness
  returns exactly its {name}`LayoutChange.before` rows.

An empty list imposes no conditions on its members. A different result,
including {name}`Footprint.wholeSystem`, requires nothing.
Proof sketch: recover each successful Boolean guard from the local result. -/
theorem checked_known (f : Footprint) (w : SqliteSystem) (expected : LayoutAssignment)
    {reads : List ReadRequirement} {writes : List RowLocation}
    (h : f.checked w expected = .known reads writes) :
    (∀ r ∈ reads, (r.location.read w).isSome) ∧
    (∀ loc ∈ writes, (loc.read w).isSome) ∧
    (expected.map (·.location.address)).Nodup ∧
    ∀ x ∈ expected, x.location.read w = some x.before := by
  cases f with
  | wholeSystem => contradiction
  | known =>
    simp only [checked] at h
    split at h
    · rename_i ok
      cases h
      simpa only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
        and_assoc] using ok
    · contradiction

/-- For every footprint, witness, expected patch and location, if
{name}`MayWrite` holds there for the original footprint, it also holds
for the result of {name}`checked` at that witness and patch. Without the
original permission there is no conclusion. Proof sketch: a fallback
admits all writes and a successful check preserves the original footprint. -/
theorem checked_writes (f : Footprint) (w : SqliteSystem) (expected : LayoutAssignment)
    (loc : RowLocation) (h : f.MayWrite loc) : (f.checked w expected).MayWrite loc := by
  cases f with
  | wholeSystem => exact h
  | known =>
    simp only [checked]
    split
    · exact h
    · trivial

/-- For every footprint, pair of systems, expected patch and Boolean,
if {name}`tryAgree` returns that Boolean, it is true exactly when the
systems satisfy {name}`Agrees` for the footprint. No conclusion follows
for a different result, including no decision.
Proof sketch: after both checks the original read list remains intact.
Apply {name}`ReadRequirement.agrees_iff` to each comparison. -/
theorem tryAgree_iff (f : Footprint) (expected : LayoutAssignment) {answer : Bool}
    (h : f.tryAgree s t expected = some answer) : answer = true ↔ f.Agrees s t := by
  cases f with
  | wholeSystem => contradiction
  | known =>
    simp only [tryAgree] at h
    split at h
    · contradiction
    · cases h
      simp [Agrees, ReadRequirement.agrees_iff]

/-- For every footprint, pair of systems, expected patch and reading,
assume the reading satisfies {name}`Belay.Core.Symbolic.Respects` for
{name}`Agrees` on that footprint and {name}`tryAgree` returns true for
the pair and patch. The two readings are then equal. If the law fails
or the comparison returns false or no decision, there is no conclusion.
Proof sketch: apply the reading law to agreement from {name}`tryAgree_iff`. -/
theorem tryAgree_respects {A : Type} (f : Footprint) (expected : LayoutAssignment)
    {read : SqliteSystem → A} (law : Belay.Core.Symbolic.Respects f.Agrees read)
    (h : f.tryAgree s t expected = some true) : read s = read t :=
  law ((f.tryAgree_iff expected h).mp rfl)

/-- For every two footprints and two readings, assume each reading
satisfies {name}`Belay.Core.Symbolic.Respects` for {name}`Agrees` on its
own footprint. The paired reading then respects agreement on the
{name}`combine` result. There is no conclusion when either law fails,
and the result places no condition on disagreeing systems.
Proof sketch: project both conjuncts of {name}`agrees_combine` and apply
the individual laws. -/
theorem combine_respects {A B : Type} (f g : Footprint)
    {left : SqliteSystem → A} {right : SqliteSystem → B}
    (a : Belay.Core.Symbolic.Respects f.Agrees left)
    (b : Belay.Core.Symbolic.Respects g.Agrees right) :
    Belay.Core.Symbolic.Respects (f.combine g).Agrees (fun s => (left s, right s)) := by
  intro s t same
  obtain ⟨x, y⟩ := (agrees_combine f g).mp same
  exact Prod.ext (a x) (b y)

end Footprint
end Belay.Sqlite.Model
