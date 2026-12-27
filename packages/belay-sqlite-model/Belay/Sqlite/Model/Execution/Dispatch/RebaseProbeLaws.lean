module

public import Belay.Sqlite.Model.Execution.Dispatch.ProbeInstallLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ComposeInstallLaws
public import Belay.Sqlite.Model.Execution.Dispatch.RebuildReadLaws
public import Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents

public section

set_option doc.verso true

/-! Compare the original layouts with the residual layouts based at
each concrete probe result. -/

namespace Belay.Sqlite.Model.RowGroup
open LayoutAssignment

/-- Reinstalling the current assignment must preserve the whole system.
This condition excludes malformed duplicate addresses where reading the
first occurrence and updating every match would change another copy. -/
def Stable (g : RowGroup) (s : SqliteSystem) : Prop :=
  install (lookup (g.patchTo g.assignment)) s = s

/-- For every stable group on a well-formed single-component system,
reconstruction to any assignment succeeds and equals installation.
There is no assertion on inconsistent input. Proof sketch: all patches
have the sample's locations and required prior rows. An unchanged patch
is the sample, whose installation is stable. -/
theorem patchTo_rebuild {g : RowGroup} {s : SqliteSystem}
    (wf : WellFormed [.permutation g] s) (stable : g.Stable s) (a : RowAssignment) :
    (g.patchTo a).rebuild s = some (install (lookup (g.patchTo a)) s) := by
  obtain ⟨_, xs, chosen, unique, rows⟩ := wf
  have eq : xs = g.patchTo g.assignment := by
    simp [sample, SqliteComponent.sample] at chosen
    exact chosen.symm
  subst xs
  have old := List.all_eq_true.mpr (fun x mem => beq_iff_eq.mpr (rows x mem).1)
  simp only [patchTo, List.map_map, Function.comp_def, List.all_map] at old unique
  unfold rebuild
  have addresses : ((g.patchTo a).map (·.location.address)).Nodup := by
    simpa only [patchTo, List.map_map, Function.comp_def] using unique
  have matchesOld : (g.patchTo a).all (fun x => x.location.read s == some x.before) := by
    simpa only [patchTo, List.all_map, Function.comp_def] using old
  rw [ite_eq_left (And.intro addresses matchesOld)]
  split
  · rename_i unchanged
    have same : g.patchTo a = g.patchTo g.assignment := by
      apply List.map_congr_left
      intro loc mem
      have h := List.all_eq_true.mp unchanged _ (List.mem_map_of_mem mem)
      simp [beq_iff_eq] at h
      simp [h]
    rw [same, stable]
  · rfl

/-- For every group, system and target, the single-component
{name}`RowCandidate.representation` relates them exactly when some
permutation of the residual pool rebuilds that target. No successful
reconstruction means the target is absent.
Proof sketch: unfold the one-factor product and empty suffix. -/
theorem single_system (g : RowGroup) (s t : SqliteSystem) :
    RowCandidate.representation.γ ⟨s, [.permutation g]⟩ t ↔
      ∃ pool, pool.Perm g.assignment.pool ∧
        (g.patchTo { g.assignment with pool }).rebuild s = some t := by
  simp [RowCandidate.representation, RowCandidate.choices, Realizes,
    SqliteComponent.Permits, layout, patchTo]
  constructor
  · rintro ⟨_, ⟨pool, perm, rfl⟩, done⟩
    exact ⟨pool, perm, done⟩
  · rintro ⟨pool, perm, done⟩
    exact ⟨_, ⟨pool, perm, rfl⟩, done⟩

/-- Every successful installation of a probe gives a stable new base.
For any group, assignments, base and new system, assume the system is
the installation of the pinned assignment and the new group has the
original locations. Then reinstalling this new group leaves it fixed.
Proof sketch: the second installation replaces the first completely. -/
theorem stable_install {g h : RowGroup} {s t : SqliteSystem}
    (locations : h.locations = g.locations)
    (base : install (lookup (g.patchTo h.assignment)) s = t) : h.Stable t := by
  subst t
  have eq : h = { g with assignment := h.assignment } := by
    cases h; cases g; simp_all
  unfold Stable
  conv => lhs; arg 1; arg 1; arg 1; rw [eq]
  exact patchTo_override g h.assignment h.assignment s

/-- For every well-formed stable group and successful probe enumeration,
each listed successor is the direct installation of its pinned assignment.
Failure or an unlisted pair imposes no condition.
Proof sketch: apply the exact probe reconstruction to the stable sample. -/
theorem countProbes_base {g : RowGroup} {s : SqliteSystem}
    (wf : WellFormed [.permutation g] s) (stable : g.Stable s)
    {k budget count : Nat} {results : List (SqliteSystem × RowGroup)}
    (ok : g.countProbes s k budget = (count, some results))
    {next : SqliteSystem × RowGroup} (mem : next ∈ results) :
    install (lookup (g.patchTo next.2.assignment)) s = next.1 := by
  have valid := (wf.1 _ List.mem_cons_self).1
  have sample := patchTo_rebuild wf stable g.assignment
  rw [stable] at sample
  have done := (countProbes_install valid ok mem sample).2
  rw [patchTo_rebuild wf stable] at done
  exact Option.some.inj done

/-- For every well-formed stable single group, key, budget and
successful {name}`countProbes` enumeration,
a system belongs to the original {name}`RowCandidate.representation`
if and only if it belongs to at least one of the returned candidates,
each interpreted on its own successor. An unlisted candidate contributes
nothing. There is no claim if enumeration fails or a premise fails.

Proof sketch: the partition law covers every permutation on the
original system. Each probe installs its pinned assignment, and the
next installation overrides it. Stability justifies skipping identical
updates in either reconstruction. -/
theorem countProbes_rebase {g : RowGroup} {s : SqliteSystem}
    (wf : WellFormed [.permutation g] s) (stable : g.Stable s)
    {k budget count : Nat} {results : List (SqliteSystem × RowGroup)}
    (ok : g.countProbes s k budget = (count, some results))
    (t : SqliteSystem) :
    RowCandidate.representation.γ ⟨s, [.permutation g]⟩ t ↔
      ∃ next ∈ results, RowCandidate.representation.γ ⟨next.1, [.permutation next.2]⟩ t := by
  have valid := (wf.1 _ List.mem_cons_self).1
  rw [countProbes_systems valid ok]
  apply exists_congr
  intro next
  apply and_congr_right
  intro hit
  rw [single_system]
  apply exists_congr
  intro pool
  have loc := (countProbes_member valid ok hit).2.1
  have base := countProbes_base wf stable ok hit
  have fixed := stable_install loc base
  rw [patchTo_rebuild wf stable, patchTo_rebuild (countProbes_wellFormed wf ok hit) fixed, ← base]
  have same (a : RowAssignment) : next.2.patchTo a =
      patchTo { g with assignment := next.2.assignment } a := by
    simp [patchTo, loc]
  rw [same, patchTo_override]

/-- For every stable single group with a well-formed base, retaining
only groups that satisfy {name}`pending` preserves precisely the systems
in {name}`RowCandidate.representation`. No claim follows for a malformed
base. Proof sketch: a nonempty location list means only pools of size
zero or one can disappear. Their only permutation is the original. -/
theorem pending_iff {g : RowGroup} {s : SqliteSystem}
    (wf : WellFormed [.permutation g] s) (stable : g.Stable s) (t : SqliteSystem) :
    RowCandidate.representation.γ ⟨s, ([g].filter pending).map SqliteComponent.permutation⟩ t ↔
      RowCandidate.representation.γ ⟨s, [.permutation g]⟩ t := by
  by_cases keep : g.pending = true
  · simp [keep]
  have present := (wf.1 _ List.mem_cons_self).2
  simp [pending, present] at keep
  have tiny : ∀ pool, pool.Perm g.assignment.pool → pool = g.assignment.pool := by
    intro pool h
    cases eq : g.assignment.pool with
    | nil => simpa [eq] using h
    | cons x xs =>
      cases xs with
      | nil => simpa [eq] using h
      | cons => simp [eq] at keep
  have drop : g.pending = false := by simp [pending, keep]
  simp only [List.filter_cons, drop, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
    List.map_nil, RowCandidate.empty_iff, single_system]
  constructor
  · rintro rfl
    exact ⟨_, List.Perm.refl _, by rw [patchTo_rebuild wf stable]; exact congrArg some stable⟩
  · rintro ⟨_, perm, hit⟩
    rw [tiny _ perm, patchTo_rebuild wf stable] at hit
    exact (Option.some.inj hit).symm.trans stable

/-- For every stable well-formed single group, key, budget and
successful {name}`countProbes` enumeration, a system belongs to the
original {name}`RowCandidate.representation` if and only if it belongs
to a returned witness with only its {name}`pending` group retained.
No assertion holds for refused enumeration or a failed premise.
Proof sketch: rebase onto each probe and discard determined components
using stability and validity of the resulting candidate. -/
theorem countProbes_pending {g : RowGroup} {s : SqliteSystem}
    (wf : WellFormed [.permutation g] s) (stable : g.Stable s)
    {k budget count : Nat} {results : List (SqliteSystem × RowGroup)}
    (ok : g.countProbes s k budget = (count, some results)) (t : SqliteSystem) :
    RowCandidate.representation.γ ⟨s, [.permutation g]⟩ t ↔
      ∃ next ∈ results, RowCandidate.representation.γ
        ⟨next.1, ([next.2].filter pending).map SqliteComponent.permutation⟩ t := by
  rw [countProbes_rebase wf stable ok]
  apply exists_congr
  intro next
  apply and_congr_right
  intro hit
  have loc := (countProbes_member (wf.1 _ List.mem_cons_self).1 ok hit).2.1
  exact (pending_iff (countProbes_wellFormed wf ok hit)
    (stable_install loc (countProbes_base wf stable ok hit)) t).symm

end Belay.Sqlite.Model.RowGroup
