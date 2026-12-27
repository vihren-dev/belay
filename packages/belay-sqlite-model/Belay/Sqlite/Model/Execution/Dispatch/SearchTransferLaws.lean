module

public import Belay.Sqlite.Model.Execution.Dispatch.ProjectedSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ProjectedSearch
import all Belay.Sqlite.Model.Execution.Dispatch.FallbackLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponentLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ReplyProjectionLaws
import all Belay.Sqlite.Model.Execution.Claims.OutputModel

public section

set_option doc.verso true

/-! Connect transfer proofs for descriptor and state pairs to observed
reply histories. A predicate may depend on the input system. -/

namespace Belay.Sqlite.Model.RowSearch

open Belay.Core.Symbolic

variable {E α β : Type}

/-- For each completion, every represented output and successor must
come from a represented input. In the absence of a gap every execution
on such an input must be represented. For an empty completion type
there are no obligations. An empty reply set requires no forward
witnesses. A gap, an empty input or no executions on represented
inputs requires no reverse witnesses. -/
structure Transfer (r : RowSearch) (c : RowCandidate)
    (run : E → SqliteSystem → ND SystemExecution) : Prop where
  /-- For each completion and each represented output and successor,
  some input represented by the candidate must produce that pair,
  even with a gap. An empty pair set or completion type requires no witnesses. -/
  sound : ∀ i out t, r.Represents out t →
    ∃ s, RowCandidate.representation.γ c s ∧ run i s ⟨out, t⟩
  /-- If the search has no gap, every output and successor produced
  by each represented input in each completion must be represented
  by the search. A gap, no completions, no represented inputs or
  no executions on those inputs impose no condition. -/
  full : r.gap = none → ∀ i s, RowCandidate.representation.γ c s →
    ∀ out t, run i s ⟨out, t⟩ → r.Represents out t

/-- Pair each observed reply with the very successor returned by
the original step, using the predicate for that completion and input. -/
def projected (p : ReplyProjection α β) (stop : Option Nat)
    (run : E → SqliteSystem → ND SystemExecution)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop)
    (i : E) (s : SqliteSystem) : ND (β × SqliteSystem) :=
  fun pair => ∃ out, run i s ⟨out, pair.2⟩ ∧
    p.meaning stop pair.2 (permits i s) out pair

/-- Assume {name}`Transfer` for any search, input slot and family of
executions. For all projections, stops and predicates, the expanded
observations satisfy {name}`History` for {name}`projected` over the
represented inputs for every completion, with coverage given by {name}`covered`. An empty
set of observations requires no forward witnesses. A search gap or
unlisted output waives the reverse implication, as does an empty
set of projected executions. An empty completion type waives both.
Proof sketch: recover the input producing each output and apply sample
soundness under that input's predicate. With coverage every output
is listed, so sampling preserves the entire descriptor. -/
theorem Transfer.history {r : RowSearch} {c : RowCandidate}
    {run : E → SqliteSystem → ND SystemExecution} (h : Transfer r c run)
    (p : ReplyProjection α β) (stop : Option Nat)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop) :
    History (fun i => RowCandidate.representation.γ c >>= projected p stop run permits i)
      (Selection.expand RowCandidate.representation.γ (r.observations p stop)) r.covered := by
  constructor
  · intro i
    rintro ⟨a, t⟩ hit
    obtain ⟨out, pair, sample⟩ := (r.expand_observations p stop (fun _ => False) a t).mp hit
    obtain ⟨s, hs, exec⟩ := h.sound i out t pair
    refine ⟨s, hs, out, exec, p.sampled_sound stop t (permits i s) out _ ?_⟩
    cases out <;> exact sample
  · intro ok i
    rintro ⟨a, t⟩ ⟨s, hs, out, actual, reply⟩
    simp [covered, List.all_eq_true] at ok
    have pair := h.full ok.1 i s hs out t actual
    apply (r.expand_observations p stop (permits i s) a t).mpr
    refine ⟨out, pair, ?_⟩
    obtain ⟨d, hd, _⟩ := pair
    rwa [ReplyProjection.sampled_listed (ok.2 out d hd)]

/-- For every well-formed candidate, evaluator and budget, fallback
satisfies {name}`Transfer` relative to the reported executions, even
on refusal. An ended call or refused expansion waives the reverse
obligation because it
creates a gap. An empty reply set requires no forward witnesses.
An empty set of reported executions requires no reverse witnesses. Proof sketch: use the fallback soundness theorem, then
exclude ended calls before applying exactness in the reverse direction. -/
theorem fallback_transfer (c : RowCandidate)
    (wf : LayoutAssignment.WellFormed c.components c.system) (budget : Nat)
    (step : SqliteSystem → SystemStep × List SystemExecution) :
    Transfer (c.fallback budget step) c (fun _ : Unit => fun s x =>
      x ∈ SystemStep.reported (step s)) := by
  constructor
  · intro _
    exact c.fallback_sound budget step wf
  · intro full _ s hs out t exec
    apply (c.fallback_exact budget step full out t).mpr
    refine ⟨s, hs, ?_⟩
    change SystemExecution.mk out t ∈ SystemStep.reported (step s) at exec
    unfold SystemStep.reported at exec
    cases eq : (step s).1 with
    | continued => rw [eq] at exec; exact exec
    | ended reason => exact False.elim (((c.fallback_gap_iff budget step).mp full).2 s hs reason eq)

/-- For every input, budget and step, each fallback reply carries a
well-formed successor. No claim is made for absent replies.
Proof sketch: every branch returns only concrete systems with empty
component lists, including expansion refusal and partial execution. -/
theorem fallback_wellFormed (c : RowCandidate) (budget : Nat)
    (step : SqliteSystem → SystemStep × List SystemExecution)
    (out : Output) (d : RowCandidate) (hit : (out, d) ∈ (c.fallback budget step).replies) :
    LayoutAssignment.WellFormed d.components d.system := by
  have concrete (r : SystemStep × List SystemExecution) (gap : Option String)
      (mem : (out, d) ∈ (RowSearch.concrete r [] gap).replies) : d.components = [] := by
    cases r with
    | mk x xs =>
      cases x <;> simp [RowSearch.concrete] at mem <;>
        obtain ⟨_, _, _, rfl⟩ := mem <;> rfl
  have empty : d.components = [] := by
    by_cases none : c.components = []
    · simp [RowCandidate.fallback, none] at hit
      exact concrete _ _ hit
    cases eq : LayoutAssignment.expand c.components c.system budget with
    | none =>
      simp [RowCandidate.fallback, none, eq] at hit
      exact concrete _ _ hit
    | some systems =>
      simp [RowCandidate.fallback, none, eq] at hit
      obtain ⟨_, ⟨s, _, rfl⟩, h⟩ := hit
      exact concrete _ _ h
  simp [empty, LayoutAssignment.WellFormed, LayoutAssignment.sample]

/-- For every inhabited family of original histories, assume the input
slots satisfy {name}`History`. Require {name}`Transfer` for every
slot and well-formedness of each returned candidate. For every
projection, stop, requested reply, predicate and limit, {name}`select`
on all search results satisfies

* {name}`Evidence.Valid` for the requested reply under {name}`projected`
  on original histories. Reverse coverage requires incoming coverage
  and {name}`covered` for every result.
* {name}`History` for the corresponding matching states. Reverse
  coverage additionally requires that no matching slot overflowed.

Empty sets require no witnesses in their direction of inclusion.
For every input slot type and source function, interpret the slot
as the candidate selected by that function. Search the slot itself,
including any scheduling information it carries.
Proof sketch: project each transfer history separately to replies and
matching states. All-results coverage implies each individual flag.
Apply {name}`select_history` to those projections. -/
theorem select_transfer [DecidableEq α] [DecidableEq β]
    {original : E → ND SqliteSystem} {C : Type} {slots : List C} {prior : Bool}
    (source : C → RowCandidate) (inputs : Nonempty E)
    (h : History original (Selection.frontier slots (fun c => RowCandidate.representation.γ (source c))) prior)
    (run : E → SqliteSystem → ND SystemExecution) (search : C → RowSearch)
    (p : ReplyProjection α β) (stop : Option Nat) (wanted : β) (limit : Option Nat)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop)
    (valid : ∀ c ∈ slots, Transfer (search c) (source c) run)
    (wf : ∀ c ∈ slots, ∀ out d, (out, d) ∈ (search c).replies →
      LayoutAssignment.WellFormed d.components d.system) :
    let results := slots.map search
    let acc := select results p stop wanted limit
    let complete := results.all covered
    let flags := acc.coverage (Coverage.after ⟨complete, complete⟩ prior)
    let step := projected p stop run permits
    acc.evidence.Valid wanted flags (fun i => original i >>= fun s => History.replies (step i s)) ∧
    History (fun i => original i >>= fun s => History.matching (step i s) wanted)
      (Selection.frontier acc.retained RowCandidate.representation.γ) flags.successors := by
  let complete := (slots.map search).all covered
  have each (ok : complete = true) (c : C) (mem : c ∈ slots) :
      (search c).covered = true := List.all_eq_true.mp ok _ (List.mem_map_of_mem mem)
  apply select_history source inputs h (projected p stop run permits) search p stop wanted limit
    ⟨complete, complete⟩ wf
  · intro c mem
    have hist := (valid c mem).history p stop permits
    constructor
    · rintro i a ⟨t, seen⟩
      obtain ⟨s, hs, pair⟩ := hist.sound i (a, t) seen
      exact ⟨s, hs, t, pair⟩
    · rintro ok i a ⟨s, hs, t, pair⟩
      exact ⟨t, hist.full (each ok c mem) i _ ⟨s, hs, pair⟩⟩
  · intro c mem
    have hist := (valid c mem).history p stop permits
    exact ⟨fun i t => hist.sound i (wanted, t),
      fun ok i t => hist.full (each ok c mem) i (wanted, t)⟩

end Belay.Sqlite.Model.RowSearch
