module

public import Belay.Sqlite.Model.Execution.Dispatch.RebaseProbeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RebaseProbeLaws
import Belay.Sqlite.Model.Execution.Dispatch.AvoidsLaws
import Belay.Sqlite.Model.Execution.Dispatch.ContinueLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents

public section

set_option doc.verso true

/-! Partition a product of permutation groups by probing any one factor.
Unrelated factors retain their locations and residual choices. -/

namespace Belay.Sqlite.Model.RowGroup
open LayoutAssignment

/-- Wrap each group as one factor of the candidate. -/
private abbrev components (gs : List RowGroup) := gs.map SqliteComponent.permutation
/-- List all physical addresses in product order. -/
private abbrev addresses (gs : List RowGroup) :=
  gs.flatMap fun g => g.locations.map RowLocation.address
/-- Concatenate the unchanged patches for the current witness. -/
private abbrev samplePatch (gs : List RowGroup) :=
  gs.flatMap fun g => g.patchTo g.assignment

/-- Sampling a list of permutation components always returns the
concatenation of their unchanged patches. -/
private theorem sample_groups (gs : List RowGroup) :
    sample (components gs) = some (samplePatch gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [show components (g :: gs) = .permutation g :: components gs from rfl, sample, ih]
    rfl

/-- For permutation components, well-formedness is equivalent to
distinct addresses, valid assignments, nonempty location lists and
the expected witness at every location.
Proof sketch: expand the unchanged sample and recover each group lookup. -/
private theorem wf_iff (gs : List RowGroup) (s : SqliteSystem) :
    WellFormed (components gs) s ↔ (addresses gs).Nodup ∧
      ∀ g ∈ gs, g.assignment.Valid ∧ g.locations ≠ [] ∧
        ∀ loc ∈ g.locations, loc.read s = some g.assignment.witness := by
  simp [WellFormed, sample_groups, samplePatch, addresses, List.map_flatMap, patchTo,
    Function.comp_def, components, SqliteComponent.Valid]
  constructor
  · rintro ⟨groups, nd, rows⟩
    exact ⟨nd, fun g m => ⟨(groups g m).1, (groups g m).2, fun loc hit => (rows _ g m loc hit rfl).1⟩⟩
  · rintro ⟨nd, groups⟩
    refine ⟨fun g m => ⟨(groups g m).1, (groups g m).2.1⟩, nd, ?_⟩
    rintro _ g m loc hit rfl
    exact ⟨(groups g m).2.2 loc hit, rfl⟩

/-- Removing groups in place also removes their addresses in place. -/
private theorem addresses_sub {gs hs : List RowGroup} (sub : hs.Sublist gs) :
    (addresses hs).Sublist (addresses gs) := by
  induction sub with
  | slnil => exact .slnil
  | cons a _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => exact ih.append_left _

/-- Every sublist of a well-formed permutation product stays well
formed on the same system, including the empty sublist. -/
private theorem wf_sub {gs hs : List RowGroup} {s : SqliteSystem}
    (wf : WellFormed (components gs) s) (sub : hs.Sublist gs) : WellFormed (components hs) s := by
  rw [wf_iff] at wf ⊢
  exact ⟨wf.1.sublist (addresses_sub sub), fun g m => wf.2 g (sub.subset m)⟩

/-- Each factor of a well-formed permutation product is well formed
as a one-group candidate on that system. -/
private theorem single {gs : List RowGroup} {g : RowGroup} {s : SqliteSystem}
    (wf : WellFormed (components gs) s) (mem : g ∈ gs) : WellFormed [.permutation g] s :=
  wf_sub (hs := [g]) wf (List.singleton_sublist.mpr mem)

/-- Every realized permutation patch has exactly the product's
addresses in their original order, regardless of the chosen pools. -/
private theorem realized_addresses {gs : List RowGroup} {xs : LayoutAssignment}
    (real : Realizes (components gs) xs) : xs.map (·.location.address) = addresses gs := by
  induction gs generalizing xs with
  | nil => cases real; rfl
  | cons g gs ih =>
    obtain ⟨a, b, ⟨pool, _, rfl⟩, later, rfl⟩ := real
    rw [List.map_append, ih later]
    simp [layout, addresses, Function.comp_def]

/-- Assuming the empty patch and each group's own sample preserve the
system, so does every realized patch whose prior and new rows agree.
Proof sketch: each group in that patch contributes its own sample. -/
private theorem fixed {gs : List RowGroup} {xs : LayoutAssignment} {s : SqliteSystem}
    (idle : install (lookup []) s = s)
    (stable : ∀ g ∈ gs, g.Stable s)
    (real : Realizes (components gs) xs) (same : ∀ x ∈ xs, x.before = x.after) :
    install (lookup xs) s = s := by
  induction gs generalizing xs with
  | nil =>
    cases real
    exact idle
  | cons g gs ih =>
    obtain ⟨a, b, ⟨pool, _, rfl⟩, later, rfl⟩ := real
    have eq : g.layout pool = g.patchTo g.assignment := by
      apply List.map_congr_left
      intro loc hit
      have rows := same _ (List.mem_append_left _ (List.mem_map_of_mem hit))
      simp only at rows
      simp [rows]
    rw [install_append, ih (fun g hit => stable g (List.mem_cons_of_mem _ hit)) later
      (fun x mem => same x (List.mem_append_right _ mem)), eq]
    exact stable g List.mem_cons_self

/-- On a well-formed permutation product with stable samples and
an inert empty patch, a target is represented exactly when installing
some realized patch gives that target.
Proof sketch: reconstruction always succeeds, and stability justifies
replacing the unchanged branch by direct installation. -/
private theorem normal {gs : List RowGroup} {s : SqliteSystem}
    (wf : WellFormed (components gs) s) (stable : ∀ g ∈ gs, g.Stable s)
    (idle : install (lookup []) s = s) (t : SqliteSystem) :
    RowCandidate.representation.γ ⟨s, components gs⟩ t ↔
      ∃ xs, Realizes (components gs) xs ∧ install (lookup xs) s = t := by
  simp [RowCandidate.representation, RowCandidate.choices]
  apply exists_congr
  intro xs
  apply and_congr_right
  intro real
  obtain ⟨u, rebuilt⟩ := rebuild_exists wf real
  rw [rebuilt, Option.some.injEq]
  unfold rebuild at rebuilt
  split at rebuilt
  · split at rebuilt
    · rename_i same
      cases rebuilt
      rw [fixed idle stable real (fun x mem => beq_iff_eq.mp (List.all_eq_true.mp same x mem))]
    · cases rebuilt; rfl
  · contradiction

/-- A patch belongs to a concatenated product exactly when it is a
concatenation of choices from the two products in order. -/
private theorem realize_append (left right : List SqliteComponent) (xs : LayoutAssignment) :
    Realizes (left ++ right) xs ↔
      ∃ a b, Realizes left a ∧ Realizes right b ∧ xs = a ++ b := by
  induction left generalizing xs with
  | nil => simp [Realizes]
  | cons c tail ih =>
    simp only [List.cons_append, Realizes, ih]
    constructor
    · rintro ⟨x, _, hit, ⟨a, b, old, more, rfl⟩, rfl⟩
      exact ⟨x ++ a, b, ⟨x, a, hit, old, rfl⟩, more, (List.append_assoc ..).symm⟩
    · rintro ⟨_, b, ⟨x, a, hit, old, rfl⟩, more, rfl⟩
      exact ⟨x, a ++ b, hit, ⟨a, b, old, more, rfl⟩, List.append_assoc ..⟩

/-- Installing two patches commutes when all addresses in their
concatenation are distinct. Proof sketch: swap the concatenated lists
by permutation and use uniqueness of addresses. -/
private theorem commute {a b : LayoutAssignment} (s : SqliteSystem)
    (nd : ((a ++ b).map (·.location.address)).Nodup) :
    install (lookup a) (install (lookup b) s) = install (lookup b) (install (lookup a) s) := by
  rw [← install_append, ← install_append, lookup_perm List.perm_append_comm nd]

/-- For a well-formed product with stable samples and an inert empty
patch, a target is represented exactly when installing a permitted layout
of the head on a represented tail system gives that target.
Proof sketch: split the first factor and compose installations. -/
private theorem split_head {g : RowGroup} {gs : List RowGroup} {s : SqliteSystem}
    (wf : WellFormed (components (g :: gs)) s) (stable : ∀ a ∈ g :: gs, a.Stable s)
    (idle : install (lookup []) s = s) (t : SqliteSystem) :
    RowCandidate.representation.γ ⟨s, components (g :: gs)⟩ t ↔
      ∃ pool, pool.Perm g.assignment.pool ∧ ∃ u,
        RowCandidate.representation.γ ⟨s, components gs⟩ u ∧ install (lookup (g.layout pool)) u = t := by
  have tail := wf_sub wf (List.Sublist.cons g (List.Sublist.refl gs))
  have later : ∀ a ∈ gs, a.Stable s := fun a m => stable a (List.mem_cons_of_mem _ m)
  rw [normal wf stable idle]
  constructor
  · rintro ⟨_, ⟨_, ys, ⟨pool, mem, rfl⟩, real, rfl⟩, eq⟩
    rw [install_append] at eq
    exact ⟨pool, mem, _, (normal tail later idle _).mpr ⟨ys, real, rfl⟩, eq⟩
  · rintro ⟨pool, mem, u, kept, eq⟩
    obtain ⟨ys, real, rfl⟩ := (normal tail later idle _).mp kept
    exact ⟨_, ⟨_, ys, ⟨pool, mem, rfl⟩, real, rfl⟩, (install_append ..).trans eq⟩

/-- For every well-formed permutation product with stable samples and
an inert empty patch, keeping only pending groups preserves membership
of every system, including when no groups remain. Missing assumptions
give no conclusion. Proof sketch: induct on the groups. A discarded
group admits only its own sample. Commute that installation past the
disjoint tail and use stability on the original witness. -/
private theorem filtering {gs : List RowGroup} {s : SqliteSystem}
    (wf : WellFormed (components gs) s) (stable : ∀ a ∈ gs, a.Stable s)
    (idle : install (lookup []) s = s) (t : SqliteSystem) :
    RowCandidate.representation.γ ⟨s, components (gs.filter pending)⟩ t ↔
      RowCandidate.representation.γ ⟨s, components gs⟩ t := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih =>
    have tail := wf_sub wf (List.Sublist.cons g (List.Sublist.refl gs))
    have later : ∀ a ∈ gs, a.Stable s := fun a m => stable a (List.mem_cons_of_mem _ m)
    have filtered := wf_sub wf (List.filter_sublist (p := pending))
    have left : ∀ a ∈ (g :: gs).filter pending, a.Stable s :=
      fun a m => stable a (List.mem_filter.mp m).1
    rw [split_head wf stable idle]
    cases keep : g.pending with
    | true =>
      simp only [List.filter_cons, keep, ↓reduceIte] at filtered left ⊢
      rw [split_head filtered left idle]
      simp only [ih tail later]
    | false =>
      simp only [List.filter_cons, keep, Bool.false_eq_true, ↓reduceIte, ih tail later]
      have present := ((wf_iff ..).mp wf).2 g List.mem_cons_self |>.2.1
      have tiny : ∀ pool, pool.Perm g.assignment.pool → pool = g.assignment.pool := by
        intro pool h
        cases eq : g.assignment.pool with
        | nil => simpa [eq] using h
        | cons x xs =>
          cases xs with
          | nil => simpa [eq] using h
          | cons => simp [pending, present, eq] at keep
      have none (u : SqliteSystem) (rep : RowCandidate.representation.γ ⟨s, components gs⟩ u) :
          install (lookup (g.layout g.assignment.pool)) u = u := by
        obtain ⟨ys, real, rfl⟩ := (normal tail later idle u).mp rep
        have fixed : install (lookup (g.layout g.assignment.pool)) s = s := stable g List.mem_cons_self
        rw [commute, fixed]
        have all : Realizes (components (g :: gs)) (g.layout g.assignment.pool ++ ys) :=
          ⟨_, ys, ⟨_, List.Perm.refl _, rfl⟩, real, rfl⟩
        rw [realized_addresses all]
        exact ((wf_iff ..).mp wf).1
      constructor
      · exact fun rep => ⟨_, List.Perm.refl _, t, rep, none t rep⟩
      · rintro ⟨pool, perm, u, rep, rfl⟩
        rwa [tiny _ perm, none u rep]

/-- Under well-formedness, stable samples and an inert empty patch,
a system is represented exactly when it results from installing choices
from the prefix, selected factor and suffix together.
Proof sketch: split the product at the prefix, then isolate the head of
the remaining choices. -/
private theorem split_product {left right : List RowGroup} {g : RowGroup} {s : SqliteSystem}
    (wf : WellFormed (components (left ++ g :: right)) s)
    (stable : ∀ a ∈ left ++ g :: right, a.Stable s)
    (idle : install (lookup []) s = s) (t : SqliteSystem) :
    RowCandidate.representation.γ ⟨s, components (left ++ g :: right)⟩ t ↔
      ∃ xs ys patch, Realizes (components left) xs ∧ Realizes (components right) ys ∧
        (SqliteComponent.permutation g).Permits patch ∧
        install (lookup (xs ++ patch ++ ys)) s = t := by
  rw [normal wf stable idle]
  simp only [components, List.map_append, List.map_cons]
  constructor
  · rintro ⟨a, real, eq⟩
    obtain ⟨xs, _, l, ⟨patch, ys, p, r, rfl⟩, rfl⟩ := (realize_append ..).mp real
    exact ⟨xs, ys, patch, l, r, p, by rwa [List.append_assoc]⟩
  · rintro ⟨xs, ys, patch, l, r, p, eq⟩
    exact ⟨_, (realize_append ..).mpr ⟨xs, _, l, ⟨patch, ys, p, r, rfl⟩, rfl⟩,
      by rwa [← List.append_assoc]⟩

/-- If all product addresses are distinct, then so are those of any
surrounding factor paired with the selected factor in either order. -/
private theorem adjacent {left right : List RowGroup} {g a : RowGroup}
    (nd : (addresses (left ++ g :: right)).Nodup) (mem : a ∈ left ++ right) :
    (addresses [a, g]).Nodup := by
  have pair : ([a, g].Sublist (left ++ g :: right)) ∨ ([g, a].Sublist (left ++ g :: right)) := by
    rcases List.mem_append.mp mem with l | r
    · exact .inl ((List.singleton_sublist.mpr l).append (List.singleton_sublist.mpr List.mem_cons_self))
    · exact .inr ((List.Sublist.cons_cons g (List.singleton_sublist.mpr r)).trans
        (List.sublist_append_right _ _))
  rcases pair with h | h
  · exact nd.sublist (addresses_sub h)
  · have other := nd.sublist (addresses_sub h)
    simp [addresses] at other ⊢
    exact List.perm_append_comm.nodup_iff.mp other

/-- A valid stable group with nonempty locations holding its witness
retains these properties after installing another group's patch when
their combined addresses are distinct.
Proof sketch: disjoint reads agree and the two installations commute. -/
private theorem transfer_other {a g : RowGroup} {s : SqliteSystem} {pinned : RowAssignment}
    (wf : a.assignment.Valid ∧ a.locations ≠ [] ∧
      ∀ loc ∈ a.locations, loc.read s = some a.assignment.witness)
    (stable : a.Stable s) (nd : (addresses [a, g]).Nodup) :
    let t := install (lookup (g.patchTo pinned)) s
    (a.assignment.Valid ∧ a.locations ≠ [] ∧
      ∀ loc ∈ a.locations, loc.read t = some a.assignment.witness) ∧ a.Stable t := by
  intro t
  refine ⟨⟨wf.1, wf.2.1, ?_⟩, ?_⟩
  · intro loc hit
    unfold t
    rw [← RowLocation.read_install_of_disjoint, wf.2.2 _ hit]
    intro x m
    obtain ⟨b, found, rfl⟩ := List.mem_map.mp m
    simp only [addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at nd
    exact (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem hit) _ (List.mem_map_of_mem found)
  · unfold Stable t
    rw [commute, stable]
    simpa [addresses, patchTo, Function.comp_def] using nd

/-- The empty patch preserves any system with a stable group. -/
private theorem idle_of_stable {g : RowGroup} {s : SqliteSystem} (stable : g.Stable s) :
    install (lookup []) s = s := by
  conv => lhs; arg 2; rw [← stable]
  rw [← install_append, List.nil_append, stable]

variable {left right : List RowGroup} {g : RowGroup} {s : SqliteSystem}
    {k budget count : Nat} {results : List (SqliteSystem × RowGroup)}
    (wf : WellFormed ((left ++ g :: right).map SqliteComponent.permutation) s)
    (stable : ∀ a ∈ left ++ g :: right, a.Stable s)
    (ok : g.countProbes s k budget = (count, some results))

include wf stable ok in
/-- After a successful probe in a stable well-formed product, every
listed result gives a well-formed product with stable factors when
replacing the selected factor on the result's own system.
Proof sketch: apply the single-group laws to the selected factor.
Address uniqueness transfers each other factor unchanged. -/
private theorem rebased {next : SqliteSystem × RowGroup} (mem : next ∈ results) :
    WellFormed (components (left ++ next.2 :: right)) next.1 ∧
      ∀ a ∈ left ++ next.2 :: right, a.Stable next.1 := by
  have hit : g ∈ left ++ g :: right := by simp
  have before := single wf hit
  have after := countProbes_wellFormed before ok mem
  have base := countProbes_base before (stable _ hit) ok mem
  have locs := (countProbes_member (before.1 _ List.mem_cons_self).1 ok mem).2.1
  obtain ⟨nd, prior⟩ := (wf_iff ..).mp wf
  rw [wf_iff, and_assoc]
  refine ⟨by simpa [addresses, locs] using nd, ?_⟩
  apply forall_and.mp
  intro a
  apply forall_and.mp
  intro member
  by_cases same : a = next.2
  · subst a
    exact ⟨((wf_iff [next.2] _).mp after).2 _ List.mem_cons_self, stable_install locs base⟩
  · have other : a ∈ left ++ right := by simpa [same] using member
    have old : a ∈ left ++ g :: right := by simp at other ⊢; grind
    rw [← base]
    exact transfer_other (prior _ old) (stable _ old) (adjacent nd other)

include wf stable ok in
/-- Consider any prefix and suffix of permutation groups around a
selected group. Assume {name}`LayoutAssignment.WellFormed` for the whole
product on the original system and {name}`Stable` for each group there.
For every key and budget where {name}`countProbes` succeeds and every
listed pair, replace the selected factor with the returned group and
keep the {name}`pending` factors. The resulting product is well formed
on the returned system, and every retained group is stable there.
When none remain, the stability condition is empty. Failed assumptions,
refusal or an unlisted pair impose no condition.

Proof sketch: use the single-group result for the chosen factor and
commute its installation with the unaffected groups. Filtering preserves
well-formedness and each remaining stability proof. -/
theorem countProbes_pending_wellFormed {next : SqliteSystem × RowGroup} (mem : next ∈ results) :
    WellFormed (((left ++ next.2 :: right).filter pending).map SqliteComponent.permutation) next.1 ∧
      ∀ a ∈ (left ++ next.2 :: right).filter pending, a.Stable next.1 := by
  obtain ⟨valid, fixed⟩ := rebased wf stable ok mem
  exact ⟨wf_sub valid List.filter_sublist, fun a m => fixed a (List.mem_filter.mp m).1⟩

include wf stable ok in
/-- For every prefix and suffix of permutation groups, selected group
and original system, assume {name}`LayoutAssignment.WellFormed` on the
whole product and {name}`Stable` on each factor. For every key and budget
where {name}`countProbes` succeeds, a system belongs to the original
{name}`RowCandidate.representation` exactly when it belongs to at least
one returned candidate. Each candidate uses its own returned system,
replaces the selected group by the returned group, and retains only
{name}`pending` factors throughout the product. Empty prefixes, suffixes
and filtered products are allowed. Refusal or a failed premise gives no
conclusion. This compares membership independently of multiplicity.

Proof sketch: split the product around the selected group and apply
{name}`countProbes_partition` to that factor. Its new base is the
installation of the pinned assignment. Use {name}`patchTo_override_product`
to replace the two installations by a single one with the original
prefix and suffix. A determined group contributes its own stable sample,
which commutes with the disjoint residual choices, so filtering preserves
the represented systems. -/
theorem countProbes_pending_product (t : SqliteSystem) :
    RowCandidate.representation.γ ⟨s, (left ++ g :: right).map SqliteComponent.permutation⟩ t ↔
      ∃ next ∈ results, RowCandidate.representation.γ
        ⟨next.1, ((left ++ next.2 :: right).filter pending).map SqliteComponent.permutation⟩ t := by
  have hit : g ∈ left ++ g :: right := by simp
  have before := single wf hit
  have valid := (before.1 _ List.mem_cons_self).1
  have law (next : SqliteSystem × RowGroup) (mem : next ∈ results) :
      RowCandidate.representation.γ
        ⟨next.1, components ((left ++ next.2 :: right).filter pending)⟩ t ↔
      ∃ xs ys pool, Realizes (components left) xs ∧ Realizes (components right) ys ∧
        pool.Perm next.2.assignment.pool ∧
        install (lookup (xs ++ g.patchTo {next.2.assignment with pool} ++ ys)) s = t := by
    obtain ⟨wf', stable'⟩ := rebased wf stable ok mem
    have idle := idle_of_stable (stable' next.2 (by simp))
    rw [filtering wf' stable' idle, split_product wf' stable' idle]
    have locs := (countProbes_member valid ok mem).2.1
    have base := countProbes_base before (stable _ hit) ok mem
    have eq (pool : List (List Value)) :
        next.2.layout pool = patchTo {g with assignment := next.2.assignment}
          {next.2.assignment with pool} := by simp [layout, patchTo, locs]
    constructor
    · rintro ⟨xs, ys, _, l, r, ⟨pool, chosen, rfl⟩, installed⟩
      rw [eq, ← base, patchTo_override_product] at installed
      exact ⟨xs, ys, pool, l, r, chosen, installed⟩
    · rintro ⟨xs, ys, pool, l, r, chosen, installed⟩
      exact ⟨xs, ys, _, l, r, ⟨pool, chosen, rfl⟩, by rwa [eq, ← base, patchTo_override_product]⟩
  rw [split_product wf stable (idle_of_stable (stable _ hit))]
  constructor
  · rintro ⟨xs, ys, patch, l, r, picked, installed⟩
    obtain ⟨next, mem, pool, chosen, rfl⟩ := (countProbes_partition valid ok patch).mp picked
    exact ⟨next, mem, (law next mem).mpr ⟨xs, ys, pool, l, r, chosen, installed⟩⟩
  · rintro ⟨next, mem, rep⟩
    obtain ⟨xs, ys, pool, l, r, chosen, installed⟩ := (law next mem).mp rep
    exact ⟨xs, ys, _, l, r, (countProbes_partition valid ok _).mpr
      ⟨next, mem, pool, chosen, rfl⟩, installed⟩

end Belay.Sqlite.Model.RowGroup
