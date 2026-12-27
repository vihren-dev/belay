module

public import Belay.Sqlite.Exploration.Schedule
import all Belay.Sqlite.Exploration.Schedule
import all Belay.Sqlite.Exploration.State
import all Belay.Sqlite.Exploration.Inspection
import all Belay.Sqlite.Exploration.InspectionLaws

public section

set_option doc.verso true

/-! Scheduling preserves input identity even when the remaining budget
cannot pay for another dispatch. -/

namespace Belay.Sqlite.Exploration
open Belay.Sqlite.Model Belay.Core.Symbolic

/-- Every schedule has exactly the supplied sources in order, for
all limits and dispatchers, including empty inputs and refused calls.
Proof sketch: generalize to a nonempty accumulator and induct on the
remaining slots. Each step prepends precisely its own source. -/
theorem Limits.sources (limits : Limits) (search : Dispatch) (slots : List RowCandidate) :
    (limits.schedule search slots).map Scheduled.source = slots := by
  have aux (xs : List RowCandidate) (acc : Limits × List Scheduled) :
      (xs.foldl (append search) acc).2.reverse.map Scheduled.source =
        acc.2.reverse.map Scheduled.source ++ xs := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons, ih]; simp [append]
  simpa [schedule] using aux slots (limits, [])

/-- Require each search under its actual assigned allowances to satisfy
{name}`RowSearch.Transfer` for the supplied execution family and each
reported successor to be well formed. With no completions only the
successor condition remains. An empty schedule imposes no conditions. -/
def State.ScheduledTransfers {E : Type} (s : State) (limits : Limits) (search : Dispatch)
    (run : E → SqliteSystem → ND SystemExecution) : Prop :=
  let entries := limits.schedule search s.frontier.slots
  (∀ e ∈ entries, RowSearch.Transfer e.result e.source run) ∧
  ∀ e ∈ entries, ∀ out d, (out, d) ∈ e.result.replies →
    LayoutAssignment.WellFormed d.components d.system

/-- Given inhabited completions, {name}`State.Valid` for the original
history and {name}`State.ScheduledTransfers` for the supplied executions,
every successful {name}`State.checkLimited` establishes {name}`CheckResult.Correct`
for complete consumption before filtering and {name}`State.Valid` for
matching histories. Quantify over all calls, inputs, projections, wanted
values, limits, execution families and row predicates. No conclusion is
required for an invocation error, invalid history, empty completion family
or failed transfer. Proof sketch: align the schedule by {name}`Limits.sources`
and apply the history and well-formedness laws to the same results. -/
theorem State.checkLimited_correct {E α β : Type} [DecidableEq α] [DecidableEq β]
    {s : State} {original : E → ND SqliteSystem} (env : Nonempty E)
    (h : s.Valid original) {call : Direct} {inputs : Inputs}
    {p : ReplyProjection α β} {wanted : β} {limits : Limits} {r : CheckResult}
    (ok : s.checkLimited call p wanted inputs limits = .ok r)
    (run : E → SqliteSystem → ND SystemExecution)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop)
    (transfer : s.ScheduledTransfers limits (call.dispatch inputs) run) :
    let step := RowSearch.projected p none run permits
    r.Correct wanted (fun i => original i >>= fun t => History.replies (step i t)) ∧
    r.next.Valid (fun i => original i >>= fun t => History.matching (step i t) wanted) := by
  let entries := limits.schedule (call.dispatch inputs) s.frontier.slots
  obtain ⟨e, next⟩ := RowFrontier.compareResults_history (front := s.frontier) entries
    Scheduled.source (limits.sources _ _) env h.1 run Scheduled.result p none wanted
    limits.maxCandidates permits transfer.1 transfer.2
  unfold checkLimited at ok
  cases eq : s.reserve inputs.operation with
  | error err => simp [eq] at ok
  | ok pair =>
    rcases pair with ⟨scope, roots⟩
    simp only [eq] at ok
    cases ok
    exact ⟨⟨e.permitted, e.forbidden, e.unique, e.multiple⟩, next,
      s.frontier.compareResults_wellFormed entries Scheduled.result p none wanted
        limits.maxCandidates transfer.2⟩

end Belay.Sqlite.Exploration
