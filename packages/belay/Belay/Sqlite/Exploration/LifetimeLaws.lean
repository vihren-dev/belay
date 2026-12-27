module

public import Belay.Sqlite.Exploration.Lifetime
import all Belay.Sqlite.Exploration.Lifetime
import all Belay.Sqlite.Exploration.Statement
import all Belay.Sqlite.Exploration.State
import all Belay.Sqlite.Exploration.StatementLaws
import all Belay.Sqlite.Exploration.InspectionLaws

public section

set_option doc.verso true

/-! A complete ordinary call fixes the possible executions. After
a restriction, a completion can include further possibilities. -/

namespace Belay.Sqlite.Exploration

open Belay.Sqlite.Model Belay.Core.Symbolic

/-- For any supplied step, extra relation and input system, include
every member of {name}`SystemStep.reported`. Include an additional execution
exactly when the step is {name}`SystemStep.ended` and the extra relation
holds on that input and execution. If both sets are empty the completion
admits no executions. -/
def completion (step : SqliteSystem → SystemStep × List SystemExecution)
    (extra : SqliteSystem → ND SystemExecution) (s : SqliteSystem) : ND SystemExecution :=
  fun x => x ∈ SystemStep.reported (step s) ∨
    (∃ reason, (step s).1 = .ended reason) ∧ extra s x

/-- For any valid input, budget and step, whole-system fallback
satisfies {name}`State.Transfers` for every family of completions.
Empty completion types impose only successor validity. Proof sketch:
lift each reported pair, then rule out ended calls in a full transfer. -/
private theorem State.fallbackTransfers {E : Type} {s : State} {original : E → ND SqliteSystem}
    (h : s.Valid original) (budget : Nat) (step : SqliteSystem → SystemStep × List SystemExecution)
    (extra : E → SqliteSystem → ND SystemExecution) :
    s.Transfers (fun c => c.fallback budget step) (fun i => completion step (extra i)) := by
  constructor
  · intro c mem
    have tr := RowSearch.fallback_transfer c (h.2 c mem) budget step
    constructor
    · intro i out t pair
      obtain ⟨u, rep, hit⟩ := tr.sound () out t pair
      exact ⟨u, rep, .inl hit⟩
    · intro full i u rep out t hit
      rcases hit with reported | ⟨⟨reason, ended⟩, _⟩
      · exact tr.full full () u rep out t reported
      · exact False.elim (((c.fallback_gap_iff budget step).mp full).2 u rep reason ended)
  · intro c _
    exact RowSearch.fallback_wellFormed c budget step

/-- Assume a nonempty completion family and {name}`State.Valid` for the
original input. For every action, external input, observed code, retention
limit, additional execution relation and row predicate, a successful
{name}`State.checkLifetime` gives {name}`CheckResult.Correct` for the
unfiltered replies and {name}`State.Valid` for the histories matching
{name}`SqlReply.done` with count zero for code zero or {name}`SqlReply.error`
with the given code otherwise. Interpret {name}`Lifetime.step` through
{name}`completion`, allowing extra executions only on ended steps.
Invocation errors give no verdict. Proof sketch: specialize fallback
transfer to the lifetime operation and apply the history theorem. -/
theorem State.checkLifetime_correct {E : Type} {s : State} {original : E → ND SqliteSystem}
    (env : Nonempty E) (h : s.Valid original) {action : Lifetime} {inputs : Inputs}
    {code : Nat} {limit : Option Nat} {r : CheckResult}
    (ok : s.checkLifetime action code inputs limit = .ok r)
    (extra : E → SqliteSystem → ND SystemExecution)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop) :
    let step := RowSearch.projected SqlReply.projection none
      (fun i => completion action.step (extra i)) permits
    let wanted := if code = 0 then SqlReply.done 0 else .error code
    r.Correct wanted (fun i => original i >>= fun t => History.replies (step i t)) ∧
    r.next.Valid (fun i => original i >>= fun t => History.matching (step i t) wanted) := by
  exact s.checkSearch_correct env h ok _ permits
    (fallbackTransfers h Resolved.expressionListingBudget action.step extra)

/-- Assume a nonempty completion family and {name}`State.Valid` for the
original input. For each saved call, external input, projection, row
predicate, observed value, additional execution relation and retention
limit, a successful {name}`State.checkPrepared` gives {name}`CheckResult.Correct`
for the unfiltered replies and {name}`State.Valid` for matching histories.
Interpret {name}`PreparedRequest.step` on those inputs through
{name}`completion`, allowing extra executions only on ended steps.
Invocation errors give no verdict. Proof sketch: apply fallback transfer
to the saved execution, then the history theorem for complete consumption. -/
theorem State.checkPrepared_correct {E α β : Type} [DecidableEq α] [DecidableEq β]
    {s : State} {original : E → ND SqliteSystem} (env : Nonempty E)
    (h : s.Valid original) {call : PreparedRequest} {inputs : Inputs}
    {p : ReplyProjection α β} {wanted : β} {limit : Option Nat} {r : CheckResult}
    (ok : s.checkPrepared call p wanted inputs limit = .ok r)
    (extra : E → SqliteSystem → ND SystemExecution)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop) :
    let step := RowSearch.projected p none
      (fun i => completion (call.step inputs) (extra i)) permits
    r.Correct wanted (fun i => original i >>= fun t => History.replies (step i t)) ∧
    r.next.Valid (fun i => original i >>= fun t => History.matching (step i t) wanted) := by
  exact s.checkSearch_correct env h ok _ permits
    (fallbackTransfers h Resolved.expressionListingBudget (call.step inputs) extra)

end Belay.Sqlite.Exploration
