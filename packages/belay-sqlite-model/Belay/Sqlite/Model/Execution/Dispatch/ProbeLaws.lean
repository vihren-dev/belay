module

public import Belay.Sqlite.Model.Execution.Dispatch.RowReadLaws
public import Belay.Sqlite.Model.Execution.Dispatch.RowWitnessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowReads
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.Ranked
public import Belay.Sqlite.Model.Execution.Dispatch.Footprints

public section

set_option doc.verso true

/-! The successful point probes partition the input layouts by their
complete answer at the key. An absent key has one answer too. -/

namespace Belay.Sqlite.Model.RowGroup
open Bags.Assignment

variable {g : RowGroup} {s : SqliteSystem} {k budget count : Nat}
  {results : List (SqliteSystem × RowGroup)}

/-- Every successful {name}`RowGroup.probe` on a valid assignment preserves its validity
and location list. Proof sketch: absence leaves the group unchanged.
Otherwise witness replacement keeps the assignment returned by the pin. -/
theorem probe_valid (valid : g.assignment.Valid) {answer : Option (List Value)}
    {next : SqliteSystem × RowGroup} (ok : g.probe s k answer = some next) :
    next.2.assignment.Valid ∧ next.2.locations = g.locations := by
  cases answer with
  | none =>
    change some (s, g) = some next at ok
    cases ok
    exact ⟨valid, rfl⟩
  | some value =>
    cases pin : g.assignment.pin k value with
    | none => simp [probe, pin] at ok
    | some t =>
      cases changed : g.assignment.replaceWitness t g.locations s with
      | none => simp [probe, pin, changed] at ok
      | some state =>
        simp [probe, pin, changed] at ok
        subst next
        exact ⟨valid.pin pin, rfl⟩

/-- For every assignment satisfying {name}`Valid` and every successful
{name}`RowGroup.countProbes`, each returned system and group pair keeps
the original locations and the residual assignment satisfies {name}`Valid`.
There is a value among {name}`answers` at the key for which {name}`RowGroup.probe`
returns that exact pair. For every layout, residual {name}`Realizes` holds
exactly when the original assignment realizes it and {name}`Answer` holds
at the key for that value. Invalid assignments and refused probes impose
no conditions.

Proof sketch: recover the input to the successful probe
from map membership, then use the exact restriction law. -/
theorem countProbes_member (valid : g.assignment.Valid)
    (ok : g.countProbes s k budget = (count, some results))
    {next : SqliteSystem × RowGroup} (mem : next ∈ results) :
    next.2.assignment.Valid ∧ next.2.locations = g.locations ∧
    ∃ answer ∈ g.assignment.answers k, g.probe s k answer = some next ∧
      ∀ rows, next.2.assignment.Realizes rows ↔ g.assignment.Realizes rows ∧ Answer rows k answer := by
  unfold countProbes at ok
  split at ok
  · simp at ok
  · rename_i replies listed
    have mapped : replies.mapM (g.probe s k) = some results := congrArg Prod.snd ok
    obtain ⟨answer, belongs, hit⟩ := mapM_option_mem _ _ _ mapped next mem
    have possible := ((collectReplies_spec _ _ _ _ (by simp) listed).2.2 answer).mp belongs
    simp only [List.not_mem_nil, or_false] at possible
    obtain ⟨v, loc⟩ := probe_valid valid hit
    exact ⟨v, loc, answer, possible, hit, probe_iff valid s k answer possible hit⟩

/-- A successful {name}`RowGroup.countProbes` on a valid assignment covers an entry
list exactly when the original assignment represents it. Refusal makes
no coverage claim. Proof sketch: every layout either contains a pair
for the key or gives the absent answer. Use the probe law in each case. -/
theorem countProbes_iff (valid : g.assignment.Valid)
    (ok : g.countProbes s k budget = (count, some results)) (rows : List (Nat × List Value)) :
    (∃ next ∈ results, next.2.assignment.Realizes rows) ↔ g.assignment.Realizes rows := by
  constructor
  · rintro ⟨next, mem, represented⟩
    obtain ⟨_, _, _, _, _, spec⟩ := countProbes_member valid ok mem
    exact ((spec rows).mp represented).1
  · intro represented
    obtain ⟨a, holds⟩ := Answer.exists_for rows k
    have listed : g.probes s k budget = some results := congrArg Prod.snd ok
    obtain ⟨next, mem, _, _, kept⟩ := (probes_iff valid s k budget listed rows a).mpr ⟨represented, holds⟩
    exact ⟨next, mem, kept⟩

/-- If two results of a successful {name}`RowGroup.countProbes` on a valid assignment
both represent the same concrete entries, the entire results agree.
Proof sketch: distinct keys determine a unique reply. The same probe
cannot return different systems or residual assignments. -/
theorem countProbes_unique (valid : g.assignment.Valid)
    (ok : g.countProbes s k budget = (count, some results))
    {x y : SqliteSystem × RowGroup} (left : x ∈ results) (right : y ∈ results)
    {rows : List (Nat × List Value)} (hx : x.2.assignment.Realizes rows)
    (hy : y.2.assignment.Realizes rows) : x = y := by
  obtain ⟨_, _, a, _, px, sx⟩ := countProbes_member valid ok left
  obtain ⟨_, _, b, _, py, sy⟩ := countProbes_member valid ok right
  obtain ⟨layout, ha⟩ := (sx rows).mp hx
  have hb := ((sy rows).mp hy).2
  have same := Answer.unique (valid.distinct layout) ha hb
  subst b
  exact Option.some.inj (px.symm.trans py)

/-- For a valid group and successful {name}`RowGroup.countProbes`, the witness of each result belongs to the original assignment.
Every layout in that result gives the same answer at the key as its
witness. No assertion follows on refusal. Proof sketch: validity gives
a residual witness. The exact restriction law puts both layouts in
the same answer class. Distinct keys exclude any other answer. -/
theorem countProbes_witness (valid : g.assignment.Valid)
    (ok : g.countProbes s k budget = (count, some results))
    {next : SqliteSystem × RowGroup} (mem : next ∈ results) :
    let witness := next.2.assignment.witness.map fun row => (row.rowid.toNat, row.values)
    g.assignment.Realizes witness ∧
    ∀ rows, next.2.assignment.Realizes rows → ∀ a, Answer rows k a ↔ Answer witness k a := by
  obtain ⟨v, _, _, _, _, spec⟩ := countProbes_member valid ok mem
  obtain ⟨before, observed⟩ := (spec _).mp (RowAssignment.witness_realizes v)
  refine ⟨before, ?_⟩
  intro rows matchRows a
  obtain ⟨original, same⟩ := (spec rows).mp matchRows
  constructor
  · intro h
    exact (Answer.unique (valid.distinct original) same h) ▸ observed
  · intro h
    exact (Answer.unique (valid.distinct before) observed h) ▸ same

end Belay.Sqlite.Model.RowGroup

namespace Belay.Sqlite.Model
open Bags.Assignment

/-- If the natural entries of a {name}`RowAssignment.witness` have distinct keys
and give the specified answer, its matching rows are exactly the
singleton row for that answer or the empty list for absence.
Proof sketch: filter the sorted entries before converting keys to integers.
The conversion preserves key equality. -/
theorem RowAssignment.witness_atKey (a : RowAssignment) {k : Nat} {answer : Option (List Value)}
    (distinct : (a.witness.map (fun r => r.rowid.toNat)).Nodup)
    (h : Answer (a.witness.map fun r => (r.rowid.toNat, r.values)) k answer) :
    ReadRequirement.atKey k a.witness = answer.toList.map (fun values => Row.mk k values) := by
  have observed := h.filter_at_key (by simpa [Function.comp_def] using distinct)
  let toRow := fun p : Nat × List Value => Row.mk p.1 p.2
  have test : (fun r : Row => r.rowid == (k : Int)) ∘ toRow =
      (fun p : Nat × List Value => p.1 == k) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [toRow]
    omega
  simp [RowAssignment.witness, Function.comp_def] at observed
  change ((a.sample.mergeSort fun x y => x.1 <= y.1).map toRow).filter
    (fun r => r.rowid == (k : Int)) = _
  rw [List.filter_map, test, observed]
  simp [toRow, Function.comp_def]

/-- For a valid assignment, any integer key and a successful
{name}`RowGroup.countProbes` at {lit}`key.toNat`, every permutation of
each result pool agrees with its witness on {name}`ReadRequirement.atKey`
at the original integer key. Refusal has no obligation.
Proof sketch: the listing law realizes each residual permutation. Use the
common answer and distinct keys to identify both filtered row lists. -/
theorem RowGroup.countProbes_atKey {g : RowGroup} (valid : g.assignment.Valid)
    {s : SqliteSystem} {key : Int} {budget count : Nat} {results : List (SqliteSystem × RowGroup)}
    (ok : g.countProbes s key.toNat budget = (count, some results))
    {next : SqliteSystem × RowGroup} (mem : next ∈ results)
    {values : List (List Value)} (perm : values.Perm next.2.assignment.pool) :
    ReadRequirement.atKey key (RowAssignment.witness { next.2.assignment with pool := values }) =
    ReadRequirement.atKey key next.2.assignment.witness := by
  obtain ⟨v, _, _, _, _, spec⟩ := countProbes_member valid ok mem
  let other : RowAssignment := { next.2.assignment with pool := values }
  have alt : next.2.assignment.Realizes (other.witness.map fun r => (r.rowid.toNat, r.values)) := by
    apply (RowAssignment.listing_iff _ v _).mpr
    exact ⟨values, by rwa [List.mem_eraseDups, Bags.mem_permutationsOf], List.Perm.refl _⟩
  have base := RowAssignment.witness_realizes v
  have ha := ((spec _).mp alt).2
  have hb := ((spec _).mp base).2
  cases key with
  | ofNat k =>
    exact (RowAssignment.witness_atKey other (by simpa [Function.comp_def] using v.distinct alt) ha).trans
      (RowAssignment.witness_atKey _ (by simpa [Function.comp_def] using v.distinct base) hb).symm
  | negSucc k =>
    have absent (a : RowAssignment) : ReadRequirement.atKey (.negSucc k) a.witness = [] := by
      simp [ReadRequirement.atKey, RowAssignment.witness, List.filter_map, Function.comp_def]
    rw [absent, absent]

end Belay.Sqlite.Model
