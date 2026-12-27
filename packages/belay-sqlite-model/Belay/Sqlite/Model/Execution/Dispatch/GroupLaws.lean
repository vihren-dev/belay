module
public import Belay.Sqlite.Model.Execution.Dispatch.ClockRetentionLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ReadSessionLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep

public import Belay.Sqlite.Model.Execution.Dispatch.FiniteTransfer
public import Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.FiniteTransfer
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import Belay.Sqlite.Model.Execution.Dispatch.SharedLayoutLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SharedLayouts
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws

public section

set_option doc.verso true

/-! Relate the finite component to the original list of complete executions.
The external clock is supplied by the execution law for the acting handle. -/

namespace Belay.Sqlite.Model

/-- After a successful traversal, an output is listed exactly when
some listed input maps to it. An empty input has no such output. -/
private theorem mapped_iff {A B : Type} {xs : List A} {ys : List B} {f : A → Option B}
    (ok : xs.mapM f = some ys) (b : B) : b ∈ ys ↔ ∃ a ∈ xs, f a = some b := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    cases head : f a <;> rw [head] at ok
    · contradiction
    cases tail : xs.mapM f <;> rw [tail] at ok
    · contradiction
    cases ok
    simp [ih tail, head, eq_comm]

/-- A successful traversal provides an output for each input member. -/
private theorem mapped_exists {A B : Type} {xs : List A} {ys : List B} {f : A → Option B}
    (ok : xs.mapM f = some ys) (a : A) (member : a ∈ xs) : ∃ b, f a = some b := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases head : f x <;> rw [head] at ok
    · contradiction
    cases tail : xs.mapM f <;> rw [tail] at ok
    · contradiction
    rcases List.mem_cons.mp member with rfl | m
    · exact ⟨_, head⟩
    · exact ih tail m

/-- Two systems passing {name}`SqliteSystem.sameContext` are equal if
lookup of the same actor returns the same clock in both. Proof sketch:
success leaves one handle on each side, so the actor is the only handle
required by {name}`SqliteSystem.eq_of_sameContext`. -/
private theorem eq_with_clock {a b : SqliteSystem} {id : Int} {clock : Clock}
    (same : a.sameContext b = true)
    (left : (a.handles.lookup id).map (fun h => h.session.state.clock) = some clock)
    (right : (b.handles.lookup id).map (fun h => h.session.state.clock) = some clock) :
    a = b := by
  apply SqliteSystem.eq_of_sameContext same
  intro i h k hmem kmem
  unfold SqliteSystem.sameContext at same
  split at same
  · rename_i j u l v ha hb
    rw [ha] at hmem left
    rw [hb] at kmem right
    simp at hmem kmem
    obtain ⟨rfl, rfl⟩ := hmem
    obtain ⟨rfl, rfl⟩ := kmem
    by_cases eid : id = i
    · simp [eid, List.lookup] at left right
      exact left.trans right.symm
    · simp [List.lookup, beq_eq_false_iff_ne.mpr eid] at left
  · contradiction

/-- For every location list and pair of systems, suppose
{name}`LayoutAssignment.between` returns a patch. If the same identifier
in both systems resolves to a handle with the same clock function, then
{name}`LayoutAssignment.rebuild` with that patch on the first system
returns the entire second system. There is no conclusion when construction
fails, the identifier is missing or the clock functions differ.

Proof sketch: recover the successful reconstruction and context check.
The patch either leaves the original system intact or applies
{name}`LayoutAssignment.install`, which preserves the actor clock by
{name}`LayoutAssignment.lookup_install`. This supplies the remaining
field for {name}`SqliteSystem.eq_of_sameContext`. -/
theorem LayoutAssignment.between_rebuild {locations : List RowLocation} {a b : SqliteSystem}
    {patch : LayoutAssignment} {id : Int} {clock : Clock}
    (ok : between locations a b = some patch)
    (left : (a.handles.lookup id).map (fun h => h.session.state.clock) = some clock)
    (right : (b.handles.lookup id).map (fun h => h.session.state.clock) = some clock) :
    patch.rebuild a = some b := by
  unfold between at ok
  generalize (locations.mapM _ : Option LayoutAssignment) = mapped at ok
  cases mapped with
  | none => contradiction
  | some changes =>
    simp only [Option.bind_eq_bind, Option.bind_some] at ok
    cases rebuilt : rebuild changes a with
    | none => simp [rebuilt] at ok
    | some target =>
      by_cases good : target.sameContext b = true
      · simp [rebuilt, guard, good] at ok
        subst patch
        have keep : (target.handles.lookup id).map (fun h => h.session.state.clock) = some clock := by
          unfold rebuild at rebuilt
          split at rebuilt
          · split at rebuilt
            · cases rebuilt; exact left
            · cases rebuilt
              rw [lookup_install, Option.map_map]
              exact left
          · contradiction
        rw [rebuilt, eq_with_clock good keep right]
      · simp [rebuilt, guard, good] at ok
        contradiction

namespace SystemExecution

/-- Name the reply guard and reconstruction check used for each
execution in {name}`groupLayouts`. -/
private abbrev patchFor (x : SystemExecution) (locations : List RowLocation)
    (y : SystemExecution) : Option LayoutAssignment := do
  guard (x.output == y.output)
  LayoutAssignment.between locations x.next y.next

/-- A patch is accepted exactly when the two outputs agree and
{name}`LayoutAssignment.between` returns that patch. -/
private theorem patchFor_iff {x y : SystemExecution} {locations : List RowLocation}
    {a : LayoutAssignment} :
    patchFor x locations y = some a ↔
      x.output = y.output ∧ LayoutAssignment.between locations x.next y.next = some a := by
  by_cases same : x.output = y.output
  · simp [patchFor, guard, same]
  · simp [patchFor, guard, same]
    intro eq; contradiction

/-- For a nonempty list sharing one actor clock, if all patches were
built successfully, an execution is listed exactly when its output
matches the first and one distinct patch rebuilds its successor.
Proof sketch: use the traversal in both directions. Each listed patch
comes from an execution whose entire successor it reproduces. -/
private theorem grouped_iff {x : SystemExecution} {rest : List SystemExecution}
    {locations : List RowLocation} {choices : List LayoutAssignment} {id : Int} {clock : Clock}
    (clocks : ∀ y ∈ x :: rest,
      (y.next.handles.lookup id).map (fun h => h.session.state.clock) = some clock)
    (mapped : (x :: rest).mapM (patchFor x locations) = some choices)
    (y : SystemExecution) :
    y ∈ x :: rest ↔ x.output = y.output ∧
      ∃ a ∈ choices.eraseDups, LayoutAssignment.rebuild a x.next = some y.next := by
  have base := clocks x List.mem_cons_self
  constructor
  · intro mem
    obtain ⟨a, picked⟩ := mapped_exists mapped y mem
    obtain ⟨out, built⟩ := patchFor_iff.mp picked
    exact ⟨out, a, List.mem_eraseDups.mpr ((mapped_iff mapped a).mpr ⟨_, mem, picked⟩),
      LayoutAssignment.between_rebuild built base (clocks _ mem)⟩
  · rintro ⟨out, a, mem, rebuilt⟩
    obtain ⟨z, hit, picked⟩ := (mapped_iff mapped a).mp (List.mem_eraseDups.mp mem)
    obtain ⟨reply, built⟩ := patchFor_iff.mp picked
    have same := Option.some.inj (rebuilt.symm.trans
      (LayoutAssignment.between_rebuild built base (clocks z hit)))
    have eq : y = z := by
      cases y; cases z
      simp only [SystemExecution.mk.injEq]
      exact ⟨out.symm.trans reply, same⟩
    exact eq.symm ▸ hit

/-- For every first execution, remaining list and location list,
suppose {name}`groupLayouts` succeeds and the same handle identifier in
every listed successor resolves to the same clock function. For every
execution, membership in the original list is then equivalent to both
of the following conditions.

* The output equals that of the first execution.
* {name}`RowCandidate.representation` for the first successor and returned
  components contains the entire successor of that execution.

This compares membership only. It imposes no order or multiplicity and
makes no claim after refusal or without the common clock. It applies
also when grouping returns an empty component list.

Proof sketch: relate the distinct patches to the original executions.
A single distinct patch must reproduce the first successor, so the empty
component product suffices. For several patches the product chooses one
entire alternative. Both directions use {name}`LayoutAssignment.between_rebuild`
to recover the full successor paired with the shared reply. -/
theorem groupLayouts_iff {x : SystemExecution} {rest : List SystemExecution}
    {locations : List RowLocation} {cs : List SqliteComponent} {id : Int} {clock : Clock}
    (clocks : ∀ y ∈ x :: rest,
      (y.next.handles.lookup id).map (fun h => h.session.state.clock) = some clock)
    (ok : x.groupLayouts rest locations = some cs) (y : SystemExecution) :
    y ∈ x :: rest ↔ x.output = y.output ∧ RowCandidate.representation.γ ⟨x.next, cs⟩ y.next := by
  unfold groupLayouts at ok
  cases empty : locations.isEmpty with
  | true => simp [empty, guard] at ok; contradiction
  | false =>
    generalize mapped : ((x :: rest).mapM _ : Option (List LayoutAssignment)) = result at ok
    simp [empty, guard] at ok
    cases result with
    | none => contradiction
    | some choices =>
      have exactChoices := grouped_iff (locations := locations) clocks mapped
      cases unique : choices.eraseDups with
      | nil => simp [unique] at ok
      | cons a more =>
        cases more with
        | nil =>
          simp [unique] at ok
          subst cs
          have self := (exactChoices x).mp List.mem_cons_self
          simp [unique] at self
          rw [exactChoices y, unique]
          have emptyPatch : LayoutAssignment.rebuild [] x.next = some x.next := by simp [LayoutAssignment.rebuild]
          simp [RowCandidate.representation, RowCandidate.choices, LayoutAssignment.Realizes,
            emptyPatch, self]
        | cons b tail =>
          simp [unique] at ok
          subst cs
          rw [exactChoices y, unique]
          simp [RowCandidate.representation, RowCandidate.choices, LayoutAssignment.Realizes,
            SqliteComponent.Permits]

/-- A projection that agrees at every successful input and output pair
gives equal mapped lists after a successful traversal. -/
private theorem mapped_projection {A B C : Type} {xs : List A} {ys : List B} {f : A → Option B}
    (ok : xs.mapM f = some ys) (g : B → C) (k : A → C)
    (law : ∀ a b, f a = some b → g b = k a) :
    ys.map g = xs.map k := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    cases head : f a <;> rw [head] at ok
    · contradiction
    cases tail : xs.mapM f <;> rw [tail] at ok
    · contradiction
    cases ok
    simp [ih tail, law _ _ head]

/-- Any successful patch lists the requested addresses and their prior
rows in order, without duplicate addresses. Every change reads its before
and after rows from the respective systems. Proof sketch: project the
successful traversal to address and prior row pairs. Reconstruction
checks distinctness, and membership recovers the two row lookups. -/
private theorem between_shape {locations : List RowLocation} {a b : SqliteSystem}
    {patch : LayoutAssignment} (ok : LayoutAssignment.between locations a b = some patch) :
    (patch.map fun x => (x.location.address, x.before)) =
      (locations.map fun loc => (loc.address, (loc.read a).getD [])) ∧
    (patch.map (·.location.address)).Nodup ∧
    ∀ x ∈ patch, x.location.read a = some x.before ∧ x.location.read b = some x.after := by
  unfold LayoutAssignment.between at ok
  generalize mapped : (locations.mapM _ : Option LayoutAssignment) = mappedPatch at ok
  cases mappedPatch with
  | none => contradiction
  | some changes =>
    simp only [Option.bind_eq_bind, Option.bind_some] at ok
    cases rebuilt : LayoutAssignment.rebuild changes a with
    | none => simp [rebuilt] at ok
    | some target =>
      by_cases good : target.sameContext b = true
      · simp [rebuilt, guard, good] at ok
        subst patch
        refine ⟨mapped_projection mapped _ _ ?_, ?_, ?_⟩
        · intro loc x hit
          cases before : loc.read a <;> cases after : loc.read b <;>
            simp [before, after] at hit
          subst x
          simp
        · unfold LayoutAssignment.rebuild at rebuilt
          split at rebuilt
          · rename_i checked; exact checked.1
          · contradiction
        · intro x member
          obtain ⟨loc, _, hit⟩ := (mapped_iff mapped x).mp member
          cases before : loc.read a <;> cases after : loc.read b <;>
            simp [before, after] at hit
          subst x
          exact ⟨before, after⟩
      · simp [rebuilt, guard, good] at ok
        contradiction

/-- For every nonempty list of executions and every list of locations,
if {name}`groupLayouts` returns components, they satisfy
{name}`LayoutAssignment.WellFormed` on the first successor. This includes
the empty product. Refusal imposes no condition and the clock functions
need not agree for this structural property.

Proof sketch: the first patch compares the first successor with itself,
and removing duplicates preserves that head. Its locations are nonempty,
its addresses distinct and every change leaves its rows intact. The
other patches use the same addresses and prior rows in the same order. -/
theorem groupLayouts_wellFormed {x : SystemExecution} {rest : List SystemExecution}
    {locations : List RowLocation} {cs : List SqliteComponent}
    (ok : x.groupLayouts rest locations = some cs) :
    LayoutAssignment.WellFormed cs x.next := by
  unfold groupLayouts at ok
  cases empty : locations.isEmpty with
  | true => simp [empty, guard] at ok; contradiction
  | false =>
    generalize mapped : ((x :: rest).mapM _ : Option (List LayoutAssignment)) = result at ok
    simp [empty, guard] at ok
    cases result with
    | none => contradiction
    | some choices =>
      change (x :: rest).mapM (patchFor x locations) = some choices at mapped
      have all := mapped_iff mapped
      rw [List.mapM_cons] at mapped
      cases head : patchFor x locations x <;> rw [head] at mapped
      · contradiction
      cases tail : rest.mapM (patchFor x locations) <;> rw [tail] at mapped
      · contradiction
      cases mapped
      rename_i a more
      simp only [Option.bind_some, List.eraseDups_cons] at ok
      cases unique : (more.filter (fun b => !(b == a))).eraseDups with
      | nil =>
        simp [unique] at ok
        subst cs
        exact ⟨fun _ h => by contradiction, [], rfl, by simp, fun _ h => by contradiction⟩
      | cons b others =>
        simp [unique] at ok
        subst cs
        obtain ⟨shape, nodup, prior⟩ := between_shape (patchFor_iff.mp head).2
        have nonempty : a ≠ [] := by
          intro nil
          simp [nil] at shape
          simp [shape] at empty
        have same : ∀ change ∈ a, change.before = change.after := by
          intro change m
          obtain ⟨left, right⟩ := prior change m
          exact Option.some.inj (left.symm.trans right)
        refine ⟨?_, a, ?_, nodup, fun ch h => ⟨(prior ch h).1, same ch h⟩⟩
        · intro component mem
          obtain rfl := List.mem_singleton.mp mem
          refine ⟨nonempty, fun ch h => (same ch h).symm, ?_⟩
          intro patch member
          rw [← unique] at member
          have listed := (List.mem_filter.mp (List.mem_eraseDups.mp member)).1
          obtain ⟨y, _, picked⟩ := (all patch).mp (List.mem_cons_of_mem _ listed)
          rw [(between_shape (patchFor_iff.mp picked).2).1, shape]
        · simp [LayoutAssignment.sample, SqliteComponent.sample]

end SystemExecution
end Belay.Sqlite.Model

namespace Belay.Sqlite.Model.SqliteSystem

/-- For every system, connection ID, optional prepared key, context,
SQL statement, handle, prepared program, optional clock, index and
parameters, suppose {name}`SqliteSystem.activeProgram` returns the handle
and program. Suppose {name}`SqliteSystem.recordedCall` continues with
a first execution, a list of further executions and no gap executions.
For every location list and component list for which
{name}`SystemExecution.groupLayouts` succeeds on these results, an
arbitrary execution belongs to the original list including its head
if and only if both conditions hold.

* Its output equals the first output.
* Its successor belongs to {name}`RowCandidate.representation` for the
  first successor paired with the grouped components.

There is no requirement if activation or grouping fails, the call ends
or it returns gap executions. Transfer through earlier components needs
a separate independence argument.

Proof sketch: reduce the selected direct or prepared call to the ordinary
plan evaluator. All its executions preserve the same input clock, so the
finite comparison suffices to reconstruct each result. -/
theorem recordedCall_groupLayouts {s : SqliteSystem} {id : Int} {key : Option Int}
    {ctx : ResolveContext} {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    {clock : Option Clock} {index : Nat} {params : List Value}
    {x : SystemExecution} {rest : List SystemExecution}
    {locations : List RowLocation} {cs : List SqliteComponent}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (call : s.recordedCall id key ctx clock index sql params =
      (.continued x.output x.next rest, []))
    (grouped : x.groupLayouts rest locations = some cs) (y : SystemExecution) :
    y ∈ x :: rest ↔ x.output = y.output ∧ RowCandidate.representation.γ ⟨x.next, cs⟩ y.next := by
  rw [recordedCall_active active] at call
  apply SystemExecution.groupLayouts_iff (id := id) (clock := h.session.state.clock) _ grouped
  intro z hz
  apply executePlan_clock s id h p ctx.profile clock index params true z
  rw [call]
  simpa only [SystemStep.executions, List.append_nil] using hz

end Belay.Sqlite.Model.SqliteSystem
