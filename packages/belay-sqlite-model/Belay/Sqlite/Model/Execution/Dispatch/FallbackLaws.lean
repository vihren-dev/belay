module

public import Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch

public section

set_option doc.verso true

/-! Whole-system fallback compares output and successor as one execution.
An ended concrete call may still supply evidence for some executions.
All statements here concern the supplied evaluator's answers and gap signal. -/

namespace Belay.Sqlite.Model

/-- For any search, output and successor, the search represents that pair
exactly when one member of {name}`RowSearch.replies` has that output and its
candidate represents that successor under {name}`RowCandidate.representation`. -/
def RowSearch.Represents (result : RowSearch) (out : Output) (next : SqliteSystem) : Prop :=
  ∃ c, (out, c) ∈ result.replies ∧ RowCandidate.representation.γ c next

/-- The concrete executions reported for one call. A completed step
supplies its own list. An ended step supplies the retained witnesses. -/
def SystemStep.reported (r : SystemStep × List SystemExecution) : List SystemExecution :=
  match r.1 with
  | .continued .. => r.1.executions
  | .ended _ => r.2

namespace RowCandidate

/-- For each witness and successor, the empty product in {name}`representation`
represents the successor exactly when it equals the witness. Proof sketch:
{name}`expand_iff` applies to the singleton expansion with one work unit. -/
theorem empty_iff (s t : SqliteSystem) :
    representation.γ ⟨s, []⟩ t ↔ t = s := by
  have ok : LayoutAssignment.expand [] s 1 = some [s] := by
    simp [LayoutAssignment.expand, LayoutAssignment.combinations, LayoutAssignment.rebuild]
  exact ((RowCandidate.mk s []).expand_iff 1 ok t).symm.trans List.mem_singleton

/-- For every step result, missing-work flag, output and successor,
{name}`RowSearch.concrete` with no residual components represents the pair
exactly when it belongs to {name}`SystemStep.reported`.
Proof sketch: use {name}`empty_iff` for the successor in each mapped reply. -/
private theorem concrete_pair (r : SystemStep × List SystemExecution)
    (missing : Option String) (out : Output) (next : SqliteSystem) :
    (RowSearch.concrete r [] missing).Represents out next ↔
      SystemExecution.mk out next ∈ SystemStep.reported r := by
  have pairs (xs : List SystemExecution) :
      (∃ c, (out, c) ∈ xs.map (fun x => (x.output, RowCandidate.mk x.next [])) ∧
        representation.γ c next) ↔ SystemExecution.mk out next ∈ xs := by
    constructor
    · rintro ⟨c, hc, h⟩
      obtain ⟨⟨o, s⟩, mem, eq⟩ := List.mem_map.mp hc
      cases eq
      obtain rfl := (empty_iff ..).mp h
      exact mem
    · intro h
      exact ⟨⟨next, []⟩, List.mem_map.mpr ⟨_, h, rfl⟩, (empty_iff ..).mpr rfl⟩
  obtain ⟨first, others⟩ := r
  cases first <;> exact pairs _

/-- For every step result and missing-work flag, {name}`RowSearch.concrete`
has no gap exactly when there is no missing-work reason and the ordinary
step is not {name}`SystemStep.ended` for any reason. -/
private theorem concrete_gap (r : SystemStep × List SystemExecution) (missing : Option String) :
    (RowSearch.concrete r [] missing).gap = none ↔
      missing = none ∧ ∀ reason, r.1 ≠ .ended reason := by
  obtain ⟨first, others⟩ := r
  cases first <;> simp [RowSearch.concrete]

variable (c : RowCandidate) (budget : Nat)
  (step : SqliteSystem → SystemStep × List SystemExecution)

/-- For any candidate and budget, fallback lists all inputs if the candidate
has no components or {name}`LayoutAssignment.expand` returns a listing.
An empty component list bypasses the expansion budget. -/
def Expanded : Prop :=
  c.components = [] ∨ (LayoutAssignment.expand c.components c.system budget).isSome

/-- For every search, replacement counters, output and successor, replacing
the work counters preserves {name}`RowSearch.Represents` in both directions. -/
private theorem work_irrelevant (r : RowSearch) (w : RowSearchWork)
    (out : Output) (next : SqliteSystem) :
    RowSearch.Represents { r with work := w } out next ↔ r.Represents out next := Iff.rfl

open scoped Classical in
/-- For every candidate, budget, evaluator, output and successor,
{name}`fallback` satisfies {name}`RowSearch.Represents` for that pair exactly
when the pair belongs to {name}`SystemStep.reported` for some evaluator
input. If {name}`Expanded` holds, the input ranges over the systems in
{name}`representation`. Otherwise it must equal the stored witness.
The reported executions include witnesses retained
by {name}`SystemStep.ended`. Proof sketch: split the empty product,
successful expansion and refusal. Use {name}`expand_iff` before flattening
the pairs reported by the concrete calls. -/
theorem fallback_pairs (out : Output) (next : SqliteSystem) :
    (c.fallback budget step).Represents out next ↔
      ∃ s, (if c.Expanded budget then representation.γ c s else s = c.system) ∧
        SystemExecution.mk out next ∈ SystemStep.reported (step s) := by
  by_cases empty : c.components = []
  · have eq : c = ⟨c.system, []⟩ := by cases c; simp_all
    rw [eq]
    simp [fallback, Expanded, empty_iff, concrete_pair]
  cases h : LayoutAssignment.expand c.components c.system budget with
  | none =>
    simp [fallback, empty, h, Expanded, work_irrelevant, concrete_pair]
  | some xs =>
    simp only [fallback, List.isEmpty_iff, empty, h, Expanded, Option.isSome_some,
      or_true, ite_true, ite_false, Id.run, pure]
    simp only [RowSearch.Represents, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨candidate, ⟨_, ⟨s, member, rfl⟩, reply⟩, successor⟩
      exact ⟨s, (c.expand_iff budget h s).mp member,
        (concrete_pair _ _ _ _).mp ⟨candidate, reply, successor⟩⟩
    · rintro ⟨s, represented, pair⟩
      obtain ⟨candidate, reply, successor⟩ := (concrete_pair _ none _ _).mpr pair
      exact ⟨candidate, ⟨_, ⟨s, (c.expand_iff budget h s).mpr represented, rfl⟩, reply⟩, successor⟩

/-- For every candidate, budget and evaluator, {name}`fallback` has no gap
exactly when {name}`Expanded` holds and for every system represented by
{name}`representation`, the evaluator's step is not {name}`SystemStep.ended`
for any reason. A refused expansion always reports a gap, even if the
witness succeeds. Proof sketch: split the three fallback paths. On a
successful expansion use {name}`List.findSome?_eq_none_iff` and
{name}`expand_iff` to quantify over all reconstructed systems. -/
theorem fallback_gap_iff :
    (c.fallback budget step).gap = none ↔
      c.Expanded budget ∧
        ∀ s, representation.γ c s → ∀ reason, (step s).1 ≠ .ended reason := by
  by_cases empty : c.components = []
  · have eq : c = ⟨c.system, []⟩ := by cases c; simp_all
    rw [eq]
    simp [fallback, Expanded, empty_iff, concrete_gap]
  cases h : LayoutAssignment.expand c.components c.system budget with
  | none => simp [fallback, empty, h, Expanded, concrete_gap]
  | some xs => simp [fallback, empty, h, Expanded, concrete_gap, List.findSome?_map,
      List.findSome?_eq_none_iff,
      c.expand_iff budget h]

/-- For every candidate satisfying {name}`LayoutAssignment.WellFormed`,
every budget, evaluator, output and successor, if {name}`fallback`
represents the pair under {name}`RowSearch.Represents`, then some input
in {name}`representation` has this pair among its {name}`SystemStep.reported`
executions, even with a gap. There is no claim for an invalid candidate or
a pair outside the search. Proof sketch: use {name}`fallback_pairs` and
{name}`witness_mem` when the product cannot be listed. -/
theorem fallback_sound (valid : LayoutAssignment.WellFormed c.components c.system)
    (out : Output) (next : SqliteSystem)
    (hit : (c.fallback budget step).Represents out next) :
    ∃ s, representation.γ c s ∧ SystemExecution.mk out next ∈ SystemStep.reported (step s) := by
  obtain ⟨s, member, result⟩ := (c.fallback_pairs budget step out next).mp hit
  refine ⟨s, ?_, result⟩
  split at member
  · exact member
  · rw [member]
    exact c.witness_mem valid

/-- For every candidate, budget and evaluator, if {name}`fallback` returns
no gap, then for every output and successor the search represents that
pair exactly when some input in {name}`representation` yields that pair
in {name}`SystemStep.executions`. No equivalence is required on a gap.
Proof sketch: {name}`fallback_gap_iff` guarantees complete expansion and
excludes every ended call. Use {name}`fallback_pairs` on those inputs. -/
theorem fallback_exact (complete : (c.fallback budget step).gap = none)
    (out : Output) (next : SqliteSystem) :
    (c.fallback budget step).Represents out next ↔
      ∃ s, representation.γ c s ∧ SystemExecution.mk out next ∈ (step s).1.executions := by
  obtain ⟨expanded, covered⟩ := (c.fallback_gap_iff budget step).mp complete
  rw [fallback_pairs]
  simp only [expanded, ite_true]
  apply exists_congr
  intro s
  apply and_congr_right
  intro member
  unfold SystemStep.reported
  cases h : (step s).1 with
  | continued => rfl
  | ended reason => exact False.elim (covered s member reason h)

end RowCandidate
end Belay.Sqlite.Model
