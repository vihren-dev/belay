module

public import Belay.Sqlite.Exploration.Statement
public import Belay.Sqlite.Exploration.InspectionLaws
import all Belay.Sqlite.Exploration.State
import all Belay.Sqlite.Exploration.Inspection
import all Belay.Sqlite.Exploration.InspectionLaws
import all Belay.Sqlite.Exploration.Statement

public section

set_option doc.verso true

/-! Lift statement transfer and successor validity to public verdicts.
A projection can merge different outputs into the same answer. -/

namespace Belay.Sqlite.Exploration

open Belay.Sqlite.Model Belay.Core.Symbolic

/-- For every reachable slot require {name}`RowSearch.Transfer` for
the supplied execution family and {name}`LayoutAssignment.WellFormed`
for each returned successor. Empty input slots impose neither condition.
With no completions only the successor condition remains. An empty
reply list needs no well-formedness proof. -/
def State.Transfers {E : Type} (s : State) (search : RowCandidate → RowSearch)
    (run : E → SqliteSystem → ND SystemExecution) : Prop :=
  (∀ c ∈ s.frontier.slots, RowSearch.Transfer (search c) c run) ∧
  ∀ c ∈ s.frontier.slots, ∀ out d, (out, d) ∈ (search c).replies →
    LayoutAssignment.WellFormed d.components d.system

/-- For every inhabited completion type, initial history satisfying
{name}`State.Valid`, search, inputs, projection, wanted reply and limit,
assume {name}`State.Transfers` for the supplied execution relation.
For every row permission predicate, {name}`RowSearch.projected` uses
it to interpret predicate-only outputs under complete consumption.
If {name}`State.checkSearch` succeeds, then:

* {name}`CheckResult.Correct` holds for the projected replies before filtering.
* {name}`State.Valid` holds for the next state with exactly the matching histories.

An invocation error yields no verdict. Proof sketch: specialize
{name}`RowFrontier.check_history` to complete consumption and preserve
the slot invariant using {name}`RowFrontier.check_wellFormed`. -/
private theorem State.checkSearch_correct {E α β : Type} [DecidableEq α] [DecidableEq β]
    {s : State} {original : E → ND SqliteSystem} (env : Nonempty E)
    (h : s.Valid original) {search : RowCandidate → RowSearch} {inputs : Inputs}
    {p : ReplyProjection α β} {wanted : β} {limit : Option Nat} {r : CheckResult}
    {handle : Option Int} (ok : s.checkSearch search p wanted inputs limit handle = .ok r)
    (run : E → SqliteSystem → ND SystemExecution)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop)
    (transfer : s.Transfers search run) :
    let step := RowSearch.projected p none run permits
    r.Correct wanted (fun i => original i >>= fun t => History.replies (step i t)) ∧
    r.next.Valid (fun i => original i >>= fun t => History.matching (step i t) wanted) := by
  obtain ⟨e, next⟩ := RowFrontier.check_history (front := s.frontier) env h.1 run
    search p none wanted limit permits transfer.1 transfer.2
  unfold checkSearch at ok
  cases eq : s.reserve inputs.operation with
  | error err => simp [eq] at ok
  | ok pair =>
    rcases pair with ⟨scope, roots⟩
    simp only [eq] at ok
    cases ok
    exact ⟨⟨e.permitted, e.forbidden, e.unique, e.multiple⟩, next,
      s.frontier.check_wellFormed _ p none wanted limit transfer.2⟩

/-- For every inhabited completion type, initial history satisfying
{name}`State.Valid`, call, inputs, projection, wanted reply and limit,
assume {name}`State.Transfers` for the supplied execution relation.
For every row permission predicate, {name}`RowSearch.projected` uses
it to interpret predicate-only outputs under complete consumption.
If {name}`State.checkDirect` succeeds, then:

* {name}`CheckResult.Correct` holds for the projected replies before filtering.
* {name}`State.Valid` holds for the next state with exactly the matching histories.

An invocation error yields no verdict. Proof sketch: specialize
{name}`RowFrontier.check_history` to complete consumption and preserve
the slot invariant using {name}`RowFrontier.check_wellFormed`. -/
theorem State.checkDirect_correct {E α β : Type} [DecidableEq α] [DecidableEq β]
    {s : State} {original : E → ND SqliteSystem} (env : Nonempty E)
    (h : s.Valid original) {call : Direct} {inputs : Inputs}
    {p : ReplyProjection α β} {wanted : β} {limit : Option Nat} {r : CheckResult}
    (ok : s.checkDirect call p wanted inputs limit = .ok r)
    (run : E → SqliteSystem → ND SystemExecution)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop)
    (transfer : s.Transfers (call.search inputs) run) :
    let step := RowSearch.projected p none run permits
    r.Correct wanted (fun i => original i >>= fun t => History.replies (step i t)) ∧
    r.next.Valid (fun i => original i >>= fun t => History.matching (step i t) wanted) := by
  exact s.checkSearch_correct env h ok run permits transfer

end Belay.Sqlite.Exploration
