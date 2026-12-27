module

public import Belay.Sqlite.Model.Execution.Dispatch.RowFrontier
public import Belay.Sqlite.Model.Execution.Dispatch.SearchTransferLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowFrontier

public section

set_option doc.verso true

/-! Establish the invariant at initialization and preserve it across
the executable search, observation and retention pipeline. -/

namespace Belay.Sqlite.Model.RowFrontier

open Belay.Core.Symbolic

/-- Interpret the compact slots together, keeping each system intact. -/
def denote (front : RowFrontier) : ND SqliteSystem :=
  Selection.frontier front.slots RowCandidate.representation.γ

/-- For every list, {name}`start` represents exactly its members, including
the empty list. Proof sketch: each candidate has no unresolved components,
so its interpretation contains only its supplied system. -/
theorem denote_start (systems : List SqliteSystem) :
    (start systems).denote = fun s => s ∈ systems := by
  funext s
  apply propext
  constructor
  · rintro ⟨c, mem, rep⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
    have eq := (RowCandidate.empty_iff t s).mp rep
    simpa [eq] using ht
  · intro mem
    exact ⟨⟨s, []⟩, List.mem_map.mpr ⟨s, mem, rfl⟩, (RowCandidate.empty_iff s s).mpr rfl⟩

/-- For every frontier, original history, entry list and source map
aligned with the slots, take any execution family and search satisfying
{name}`RowSearch.Transfer` with {name}`LayoutAssignment.WellFormed` replies.
Assume inhabited completions and {name}`History` for the original frontier.
For every projection, stop, wanted reply, retention limit and permission
predicate, {name}`compareResults` gives:

* {name}`Evidence.Valid` before filtering for the replies of
  {name}`RowSearch.projected`.
* {name}`History` for the successors matching the wanted reply.

Empty completion types, invalid histories, misalignment, failed transfers
or ill-formed replies require neither claim. Empty lists impose no
member obligations. Missing coverage requires no completeness in that
dimension, but every reported witness still needs justification.
Proof sketch: eliminate the scheduling
data from frontier membership, then apply {name}`RowSearch.select_transfer`. -/
theorem compareResults_history {E α β C : Type} [DecidableEq α] [DecidableEq β]
    {original : E → ND SqliteSystem} {front : RowFrontier}
    (entries : List C) (source : C → RowCandidate) (aligned : entries.map source = front.slots)
    (inputs : Nonempty E) (h : History original front.denote front.complete)
    (run : E → SqliteSystem → ND SystemExecution) (search : C → RowSearch)
    (p : ReplyProjection α β) (stop : Option Nat) (wanted : β) (limit : Option Nat)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop)
    (valid : ∀ c ∈ entries, RowSearch.Transfer (search c) (source c) run)
    (wf : ∀ c ∈ entries, ∀ out d, (out, d) ∈ (search c).replies →
      LayoutAssignment.WellFormed d.components d.system) :
    let result := front.compareResults (entries.map search) p stop wanted limit
    let step := RowSearch.projected p stop run permits
    result.evidence.Valid wanted result.coverage
      (fun i => original i >>= fun s => History.replies (step i s)) ∧
    History (fun i => original i >>= fun s => History.matching (step i s) wanted)
      result.next.denote result.next.complete := by
  have eq : Selection.frontier entries (fun c => RowCandidate.representation.γ (source c)) =
      front.denote := by
    funext u
    simp [denote, ← aligned, Selection.frontier]
    constructor
    · rintro ⟨c, mem, rep⟩
      exact ⟨_, ⟨c, mem, rfl⟩, rep⟩
    · rintro ⟨_, ⟨c, mem, rfl⟩, rep⟩
      exact ⟨c, mem, rep⟩
  rw [← eq] at h
  obtain ⟨e, next⟩ := RowSearch.select_transfer (slots := entries) source inputs h run search p stop wanted limit permits valid wf
  obtain ⟨seen, summary, sound, full⟩ := e.justified
  exact ⟨⟨inputs, seen, summary, sound, fun ok => full (Bool.and_eq_true_iff.mp ok).2⟩, next⟩

/-- For every nonempty completion type and any input satisfying
{name}`History`, assume {name}`RowSearch.Transfer` for each search and
well-formed successor slots. For every projection, stop, requested
reply, predicate and limit, {name}`check` gives

* {name}`Evidence.Valid` for the requested observation across all original
  histories, with observation coverage withheld for an empty frontier.
* {name}`History` for the new frontier and original matching successors.

In either case empty sets require no witnesses from that direction
and a false coverage flag waives reverse inclusion. Proof sketch:
use {name}`compareResults_history` with the identity schedule. -/
theorem check_history {E α β : Type} [DecidableEq α] [DecidableEq β]
    {original : E → ND SqliteSystem} {front : RowFrontier}
    (inputs : Nonempty E) (h : History original front.denote front.complete)
    (run : E → SqliteSystem → ND SystemExecution) (search : RowCandidate → RowSearch)
    (p : ReplyProjection α β) (stop : Option Nat) (wanted : β) (limit : Option Nat)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop)
    (valid : ∀ c ∈ front.slots, RowSearch.Transfer (search c) c run)
    (wf : ∀ c ∈ front.slots, ∀ out d, (out, d) ∈ (search c).replies →
      LayoutAssignment.WellFormed d.components d.system) :
    let result := front.check search p stop wanted limit
    let step := RowSearch.projected p stop run permits
    result.evidence.Valid wanted result.coverage
      (fun i => original i >>= fun s => History.replies (step i s)) ∧
    History (fun i => original i >>= fun s => History.matching (step i s) wanted)
      result.next.denote result.next.complete := by
  exact compareResults_history front.slots id (List.map_id _) inputs h run search p stop wanted
    limit permits valid wf

end Belay.Sqlite.Model.RowFrontier
