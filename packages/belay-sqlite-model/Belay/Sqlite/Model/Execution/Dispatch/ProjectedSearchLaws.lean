module

public import Belay.Sqlite.Model.Execution.Dispatch.ProjectedSearch
public import Belay.Sqlite.Model.Execution.Dispatch.ReplyProjectionLaws
public import Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ProjectedSearch
import all Belay.Sqlite.Model.Execution.Dispatch.ReplyProjectionLaws
import all Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import all Belay.Sqlite.Model.Execution.Claims.OutputModel

public section

set_option doc.verso true

/-! Lift bounded witness selection through the union of actual
SQLite output and candidate pairs, without assuming independent replies. -/

namespace Belay.Sqlite.Model.RowSearch

open Belay.Core.Symbolic

variable {α β : Type}

/-- Expand all orders of the listed samples. Each execution keeps its
own successor, even when two executions have the same observation. -/
def observations (result : RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) : ND (β × RowCandidate) :=
  (fun pair => pair ∈ result.replies : ND (Output × RowCandidate)) >>= fun pair =>
    p.meaning stop pair.2 (fun _ => False) (ReplyProjection.sampled pair.1)

/-- For every result, projection, stop and requested reply, the list
{name}`project` satisfies {name}`Representatives` for {name}`observations`
at that reply. The guarantee includes duplicate pairs and an empty
result. It concerns sampled results even if search coverage was lost.
Proof sketch: apply the projection theorem to each individual pair
then union the representatives with the original input witnesses. -/
theorem project_correct [DecidableEq α] (result : RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β) :
    Representatives wanted (fun z => z ∈ result.project p stop wanted)
      (result.observations p stop) := by
  let src : ND (Output × RowCandidate) := fun pair => pair ∈ result.replies
  let selected := fun pair : Output × RowCandidate =>
    (fun z => z ∈ p.examples stop wanted pair.2 pair.1 : ND (β × RowCandidate))
  have eq : (fun z => z ∈ result.project p stop wanted : ND (β × RowCandidate)) =
      (src >>= selected) := by
    funext z
    exact propext List.mem_flatMap
  rw [eq]
  exact Representatives.bind src (fun pair _ =>
    p.examples_correct stop wanted pair.2 (fun _ => False) pair.1)

/-- For every output, candidate, projection, stop and pair, expanding
the compact successor in the sampled descriptor coincides with choosing
a represented concrete successor and interpreting that same descriptor.
The row predicate can be arbitrary because the sample is listed or
unmodeled. Proof sketch: each row sequence is paired with the same
successor. Exchange its witness with the concrete state witness. -/
private theorem meaning_expand (out : Output) (c : RowCandidate)
    (p : ReplyProjection α β) (stop : Option Nat)
    (permits : Bags.Ranked ResultRow → Prop) (a : β) (s : SqliteSystem) :
    (∃ d, p.meaning stop c (fun _ => False) (ReplyProjection.sampled out) (a, d) ∧
      RowCandidate.representation.γ d s) ↔
      RowCandidate.representation.γ c s ∧
      p.meaning stop s permits (ReplyProjection.sampled out) (a, s) := by
  have rows (src : ND (List ResultRow)) :
      (∃ d, ((fun xs => (p.rows (RowDelivery.observe p.project stop xs), c)) <$> src) (a, d) ∧
        RowCandidate.representation.γ d s) ↔
      RowCandidate.representation.γ c s ∧
        ((fun xs => (p.rows (RowDelivery.observe p.project stop xs), s)) <$> src) (a, s) := by
    constructor
    · rintro ⟨d, ⟨xs, valid, eq⟩, rep⟩
      cases eq
      exact ⟨rep, xs, valid, rfl⟩
    · rintro ⟨rep, xs, valid, eq⟩
      cases eq
      exact ⟨c, ⟨xs, valid, rfl⟩, rep⟩
  cases out with
  | rows r | permitted r => exact rows r.arrange
  | oneOf rs => exact rows (fun xs => ∃ r ∈ rs, r.arrange xs)
  | done _ | error _ | unmodeled _ =>
    simp [ReplyProjection.sampled, ReplyProjection.meaning, and_assoc, exists_and_left] <;> try exact and_comm

/-- For any search, stop and projection, the expansion of {name}`observations`
contains a reply and state exactly when some output paired with that
state in {name}`Represents` permits the reply under its sampled meaning for the same stop.
This holds for any chosen predicate and does not assert search coverage.
Proof sketch: exchange the pair and candidate witnesses, using the
fixed-successor law for the very same output. -/
theorem expand_observations (result : RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (permits : Bags.Ranked ResultRow → Prop) (a : β) (s : SqliteSystem) :
    Selection.expand RowCandidate.representation.γ (result.observations p stop) (a, s) ↔
      ∃ out, result.Represents out s ∧
        p.meaning stop s permits (ReplyProjection.sampled out) (a, s) := by
  constructor
  · rintro ⟨d, ⟨⟨out, c⟩, mem, hit⟩, state⟩
    obtain ⟨represented, reply⟩ := (meaning_expand out c p stop permits a s).mp ⟨d, hit, state⟩
    exact ⟨out, ⟨c, mem, represented⟩, reply⟩
  · rintro ⟨out, ⟨c, mem, represented⟩, reply⟩
    obtain ⟨d, hit, state⟩ := (meaning_expand out c p stop permits a s).mpr ⟨represented, reply⟩
    exact ⟨d, ⟨(out, c), mem, hit⟩, state⟩

/-- Each observed successor is well formed when all supplied candidates
are well formed, for any projection and stop. No witness is needed for
an empty set. Proof sketch: recover the paired slot in each output case. -/
theorem observed_wellFormed (r : RowSearch) (p : ReplyProjection α β) (stop : Option Nat)
    (wf : ∀ out c, (out, c) ∈ r.replies →
      LayoutAssignment.WellFormed c.components c.system)
    (a : β) (d : RowCandidate) (mem : r.observations p stop (a, d)) :
    LayoutAssignment.WellFormed d.components d.system := by
  obtain ⟨⟨out, c⟩, hit, answer⟩ := mem
  have eq : d = c := by
    change p.meaning stop c _ (ReplyProjection.sampled out) (a, d) at answer
    cases out with
    | rows _ | oneOf _ | permitted _ =>
      obtain ⟨_, _, eq⟩ := answer
      exact congrArg Prod.snd eq
    | done _ | error _ => exact congrArg Prod.snd answer
    | unmodeled _ => contradiction
  subst d
  exact wf out c hit

/-- For every projection and stop, each member of {name}`observations`
has a concrete successor provided every candidate in {name}`replies`
is well formed. This is vacuous for an empty observation set.
Proof sketch: every descriptor preserves its paired successor. Apply
{name}`RowCandidate.witness_mem` to that same candidate. -/
theorem live (r : RowSearch) (p : ReplyProjection α β) (stop : Option Nat)
    (wf : ∀ out c, (out, c) ∈ r.replies →
      LayoutAssignment.WellFormed c.components c.system)
    (a : β) (d : RowCandidate) (mem : r.observations p stop (a, d)) :
    ∃ t, RowCandidate.representation.γ d t := by
  exact ⟨_, d.witness_mem (r.observed_wellFormed p stop wf a d mem)⟩

/-- Assume a valid input history over an inhabited completion type
and well-formed candidates returned for each input. Assume per-input
history guarantees for both the replies before filtering and states
matching the requested reply after {name}`Selection.expand`, relative
to the given original transition. For every projection, stop, requested
reply and retention limit the result of {name}`select` satisfies

* {name}`Evidence.Valid` for replies of the original history, with
  reverse inclusion required only with incoming and observation coverage.
* {name}`History` for matching states, with reverse inclusion required
  only with incoming and successor coverage and no dropped match.

Both directions require no witnesses from empty source sets.
For every input slot type and source function, interpret the slot
as the candidate selected by that function. Search the slot itself,
including any scheduling information it carries.
Proof sketch: use the per-input projection and inhabitedness theorems
with {name}`Selection.check_slots`. Concatenation after mapping a
search over the slots is the same list as one flatMap. -/
theorem select_history [DecidableEq α] [DecidableEq β] {E : Type}
    {original : E → ND SqliteSystem} {C : Type} {slots : List C} {prior : Bool}
    (source : C → RowCandidate) (inputs : Nonempty E)
    (h : History original (Selection.frontier slots (fun c => RowCandidate.representation.γ (source c))) prior)
    (step : E → SqliteSystem → ND (β × SqliteSystem)) (search : C → RowSearch)
    (p : ReplyProjection α β) (stop : Option Nat) (wanted : β) (limit : Option Nat)
    (cov : Coverage)
    (wf : ∀ c ∈ slots, ∀ out d, (out, d) ∈ (search c).replies →
      LayoutAssignment.WellFormed d.components d.system)
    (outputs : ∀ c ∈ slots, History (fun i => RowCandidate.representation.γ (source c) >>=
      fun s => History.replies (step i s)) (History.replies
        (Selection.expand RowCandidate.representation.γ ((search c).observations p stop)))
        cov.observations)
    (states : ∀ c ∈ slots, History (fun i => RowCandidate.representation.γ (source c) >>=
      fun s => History.matching (step i s) wanted) (History.matching
        (Selection.expand RowCandidate.representation.γ ((search c).observations p stop))
        wanted) cov.successors) :
    let acc := select (slots.map search) p stop wanted limit
    let flags := acc.coverage (cov.after prior)
    acc.evidence.Valid wanted flags (fun i => original i >>= fun s => History.replies (step i s)) ∧
    History (fun i => original i >>= fun s => History.matching (step i s) wanted)
      (Selection.frontier acc.retained RowCandidate.representation.γ) flags.successors := by
  simp only [select, List.flatMap_map]
  exact Selection.check_slots (decode := RowCandidate.representation.γ) inputs h step (fun c => (search c).project p stop wanted)
    (fun c => (search c).observations p stop) wanted limit cov
    (fun c _ => (search c).project_correct p stop wanted)
    (fun c mem => (search c).live p stop (wf c mem)) outputs states

end Belay.Sqlite.Model.RowSearch
