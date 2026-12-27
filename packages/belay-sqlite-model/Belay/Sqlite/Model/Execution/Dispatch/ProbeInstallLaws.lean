module

public import Belay.Sqlite.Model.Execution.Dispatch.ProbeLaws
public import Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowReads
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import Belay.Sqlite.Model.Bags.OrderLaws

public section

set_option doc.verso true

/-! A point probe selects a complete, permitted replacement of every
copy in the group. -/

namespace Belay.Sqlite.Model

namespace RowAssignment

/-- Read each physical witness row as a natural key and a full payload
so its order can be compared with the residual assignment. -/
private def entries (a : RowAssignment) : List (Nat × List Value) :=
  a.witness.map fun row => (row.rowid.toNat, row.values)

/-- Converting all witness keys to naturals and back recovers the
original rows because every witness key originates as a natural. -/
private theorem roundtrip (a : RowAssignment) :
    (entries a).map (fun p => Row.mk p.1 p.2) = a.witness := by
  simp [entries, witness, Function.comp_def]

/-- If a valid source assignment realizes a witness, the witness keys
increase strictly. Proof sketch: combine distinctness with sort order. -/
private theorem sorted (a : RowAssignment) {source : RowAssignment} (valid : source.Valid)
    (ok : source.Realizes (entries a)) :
    (entries a).Pairwise (fun i j => i.1 < j.1) := by
  have unique := valid.distinct ok
  unfold entries at unique
  rw [List.Nodup, List.pairwise_map, List.pairwise_map] at unique
  rw [entries, List.pairwise_map]
  exact ((witness_ordered a).and unique).imp fun {i j} h =>
    Nat.lt_of_le_of_ne (Int.toNat_le_toNat h.1) h.2

/-- For every valid source assignment and any second assignment,
suppose the source realizes the natural keys and values of the second
assignment's {name}`witness`. Some permutation of the source pool then
yields that exact witness with the original slots and pins. Invalid
sources and witnesses outside the domain impose no condition.

Proof sketch: {name}`listing_iff` supplies agreement up to permutation.
The keys increase strictly in both lists, hence the lists agree in
order. Restoring integer keys recovers the physical witnesses. -/
theorem witness_eq_of_realizes {a b : RowAssignment} (valid : a.Valid)
    (ok : a.Realizes (b.witness.map fun row => (row.rowid.toNat, row.values))) :
    ∃ values, values.Perm a.pool ∧ b.witness = witness { a with pool := values } := by
  obtain ⟨values, mem, perm⟩ := (listing_iff a valid _).mp ok
  have picked := Bags.mem_permutationsOf.mp (List.mem_eraseDups.mp mem)
  have eq := perm.eq_of_pairwise (le := fun i j => i.1 < j.1)
    (fun _ _ _ _ h g => False.elim (Nat.lt_asymm h g)) (sorted b valid ok)
    (sorted { a with pool := values } valid (ok.perm perm.symm))
  exact ⟨_, picked, (roundtrip b).symm.trans ((congrArg (List.map (fun p : Nat × List Value =>
    Row.mk p.1 p.2)) eq).trans (roundtrip _))⟩

end RowAssignment

namespace RowGroup

variable {g : RowGroup} {s : SqliteSystem} {k budget count : Nat}
  {results : List (SqliteSystem × RowGroup)} {next : SqliteSystem × RowGroup}

/-- For every valid group assignment and every target assignment whose
witness entries the group realizes, {name}`patchTo` gives a patch permitted
by the original permutation component. This holds even with no locations.
There is no claim if either assumption fails. Proof sketch: recover a
pool order with exactly the target witness and use it at every location. -/
theorem patchTo_permitted (valid : g.assignment.Valid) {pinned : RowAssignment}
    (ok : g.assignment.Realizes (pinned.witness.map fun row => (row.rowid.toNat, row.values))) :
    (SqliteComponent.permutation g).Permits (g.patchTo pinned) := by
  obtain ⟨values, chosen, eq⟩ := RowAssignment.witness_eq_of_realizes valid ok
  exact ⟨values, chosen, by simp only [patchTo, layout, eq]⟩

/-- For every group, system, key and answer, suppose {name}`probe` yields
a pair and the group's own sample patch rebuilds the original system.
The patch to the returned assignment rebuilds the complete returned
system from that same original system. A failed probe or failed sample
check gives no conclusion.

Proof sketch: absence uses the original system and sample. For a present
payload, recover the actual {name}`LayoutAssignment.rebuild` call after
pinning and retain its exact result. -/
theorem probe_rebuild {answer : Option (List Value)}
    (ok : g.probe s k answer = some next)
    (sample : (g.patchTo g.assignment).rebuild s = some s) :
    (g.patchTo next.2.assignment).rebuild s = some next.1 := by
  cases answer with
  | none => cases ok; exact sample
  | some value =>
    cases pin : g.assignment.pin k value with
    | none => simp [probe, pin] at ok
    | some t =>
      cases changed : (g.patchTo t).rebuild s with
      | none => simp [probe, pin, changed] at ok
      | some state =>
        simp [probe, pin, changed] at ok
        subst next
        exact changed

/-- For every group with valid assignment, system, key and budget,
suppose {name}`countProbes` succeeds and the group's sample patch rebuilds
the original system. For every listed pair, the patch to its assignment
is permitted by the original component, and rebuilding with that patch
gives the pair's entire system. Refusal, a failed premise or an unlisted
pair imposes no condition.

Proof sketch: use {name}`countProbes_witness` to obtain the permitted
patch. Recover the probe that produced the pair and use
{name}`probe_rebuild` to identify its system. -/
theorem countProbes_install (valid : g.assignment.Valid)
    (ok : g.countProbes s k budget = (count, some results)) (mem : next ∈ results)
    (sample : (g.patchTo g.assignment).rebuild s = some s) :
    (SqliteComponent.permutation g).Permits (g.patchTo next.2.assignment) ∧
      (g.patchTo next.2.assignment).rebuild s = some next.1 := by
  obtain ⟨_, _, _, _, hit, _⟩ := countProbes_member valid ok mem
  exact ⟨patchTo_permitted valid (countProbes_witness valid ok mem).1,
    probe_rebuild hit sample⟩

/-- For every candidate consisting of one permutation component,
suppose {name}`LayoutAssignment.WellFormed` holds on its witness system.
For every successful {name}`countProbes` at any key and budget, the
system of each listed pair belongs to {name}`RowCandidate.representation`
of the original candidate. A failed premise or an empty result list
imposes no condition.

Proof sketch: the checked sample rebuilds the witness. The permitted
patch from {name}`countProbes_install` is a choice of the one component,
so it witnesses membership of the complete system. -/
theorem countProbes_represented (wf : LayoutAssignment.WellFormed [.permutation g] s)
    (ok : g.countProbes s k budget = (count, some results)) (mem : next ∈ results) :
    RowCandidate.representation.γ ⟨s, [.permutation g]⟩ next.1 := by
  obtain ⟨good, a, chosen, unique, rows⟩ := wf
  have valid := (good (.permutation g) List.mem_cons_self).1
  have eq : a = g.patchTo g.assignment := by
    simp [LayoutAssignment.sample, SqliteComponent.sample] at chosen
    exact chosen.symm
  subst a
  have sample : (g.patchTo g.assignment).rebuild s = some s := by
    have old := List.all_eq_true.mpr (fun x mem => beq_iff_eq.mpr (rows x mem).1)
    have unchanged := List.all_eq_true.mpr (fun x mem => beq_iff_eq.mpr (rows x mem).2)
    simp only [LayoutAssignment.rebuild, old, unchanged, unique, and_self, ↓reduceIte]
  obtain ⟨permitted, built⟩ := countProbes_install valid ok mem sample
  simp only [RowCandidate.representation, RowCandidate.choices, LayoutAssignment.Realizes]
  exact ⟨_, ⟨_, ⟨_, [], permitted, rfl, (List.append_nil _).symm⟩, rfl⟩, built⟩

/-- For any valid assignment, the natural entries of a witness formed
by permuting the pool belong to the original assignment. -/
private theorem permuted_realizes {a : RowAssignment} (valid : a.Valid)
    {values : List (List Value)} (perm : values.Perm a.pool) :
    a.Realizes ((RowAssignment.witness { a with pool := values }).map
      fun row => (row.rowid.toNat, row.values)) := by
  apply (RowAssignment.listing_iff a valid _).mpr
  exact ⟨values, List.mem_eraseDups.mpr (Bags.mem_permutationsOf.mpr perm), List.Perm.refl _⟩

/-- For every group with valid assignment and any successful
{name}`countProbes` on a system, key and budget, a patch is permitted by
the original component exactly when some result and some permutation
of its residual pool yield that patch via {name}`patchTo` on the original
group. This compares patch membership, with no assertion about duplicate
patches or order. Refusal and invalid assignments impose no condition.

Proof sketch: pass the witness entries through {name}`countProbes_iff`
in both directions. Recover each exact sorted witness using
{name}`RowAssignment.witness_eq_of_realizes`. The original group supplies
the prior rows and every target location throughout. -/
theorem countProbes_partition (valid : g.assignment.Valid)
    (ok : g.countProbes s k budget = (count, some results)) (patch : LayoutAssignment) :
    (SqliteComponent.permutation g).Permits patch ↔
      ∃ next ∈ results, ∃ values, values.Perm next.2.assignment.pool ∧
        patch = g.patchTo { next.2.assignment with pool := values } := by
  constructor
  · rintro ⟨pool, perm, rfl⟩
    obtain ⟨next, hit, kept⟩ := (countProbes_iff valid ok _).mpr (permuted_realizes valid perm)
    have v := (countProbes_member valid ok hit).1
    obtain ⟨values, chosen, eq⟩ := RowAssignment.witness_eq_of_realizes
      (b := { g.assignment with pool }) v kept
    exact ⟨next, hit, values, chosen, by simp only [patchTo, layout, eq]⟩
  · rintro ⟨next, hit, values, chosen, rfl⟩
    apply patchTo_permitted valid
    apply (countProbes_iff valid ok _).mp
    exact ⟨next, hit, permuted_realizes (countProbes_member valid ok hit).1 chosen⟩

/-- For every group with valid assignment and every successful
{name}`countProbes` on a system, key and budget, a system belongs to the
original single-component {name}`RowCandidate.representation` exactly
when some result and some permutation of its residual pool yield a patch
that rebuilds that system from the original witness. The claim concerns
reconstruction from the original base only. Failed reconstructions add
no members. Invalid assignments and refusal impose no condition.

Proof sketch: unfold the single choice in the representation and use
{name}`countProbes_partition` to replace its domain by the union of
the residual choices. Keep the same reconstruction in both directions. -/
theorem countProbes_systems (valid : g.assignment.Valid)
    (ok : g.countProbes s k budget = (count, some results)) (t : SqliteSystem) :
    RowCandidate.representation.γ ⟨s, [.permutation g]⟩ t ↔
      ∃ next ∈ results, ∃ values, values.Perm next.2.assignment.pool ∧
        (g.patchTo { next.2.assignment with pool := values }).rebuild s = some t := by
  simp [RowCandidate.representation, RowCandidate.choices, LayoutAssignment.Realizes,
    countProbes_partition valid ok]
  constructor
  · rintro ⟨_, ⟨a, b, listed, values, perm, rfl⟩, rebuilt⟩
    exact ⟨a, b, listed, values, perm, rebuilt⟩
  · rintro ⟨a, b, listed, values, perm, rebuilt⟩
    exact ⟨_, ⟨a, b, listed, values, perm, rfl⟩, rebuilt⟩

end RowGroup
end Belay.Sqlite.Model
