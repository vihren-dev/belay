module

public import Belay.Sqlite.Exploration.StatementLaws
import all Belay.Sqlite.Exploration.State
import all Belay.Sqlite.Exploration.Inspection
import all Belay.Sqlite.Exploration.InspectionLaws
import all Belay.Sqlite.Exploration.Statement
import all Belay.Sqlite.Exploration.StatementLaws

public section

set_option doc.verso true

/-! Inspect the connection immediately after the statement and compare
both observations as one reply. -/

namespace Belay.Sqlite.Exploration

open Belay.Sqlite.Model Belay.Core.Symbolic

/-- Check the complete statement observation together with a field of
the same successor. For example, observe the result and the connection's
change counter. An unknown field makes that pair unavailable. -/
def State.checkJoint [DecidableEq α] [DecidableEq β] [DecidableEq δ] (s : State)
    (call : Direct) (p : ReplyProjection α β) (read : RowFrontier.Inspection δ)
    (wanted : β × δ) (inputs : Inputs := {}) (maxCandidates : Option Nat := none) :
    Except ExplorationError CheckResult :=
  match s.reserve inputs.operation with
  | .error e => .error e
  | .ok (_, roots) =>
    let r := s.frontier.checkJoint (call.search inputs) p none wanted maxCandidates call.handle read
    let missing := r.searches.any fun result => result.replies.any fun pair =>
      (read (pair.2.system.inspect call.handle)).isNone
    let field := if missing then
        [Gap.mk .missingInput inputs.operation
          s!"Unknown field after execution on handle {call.handle}. Supply the missing connection data."]
      else []
    let gaps := s.reasons inputs.operation r ++ field
    .ok {
      next := ⟨r.next, roots, gaps.head?⟩
      conformance := r.evidence.conformance r.coverage
      uniqueness := r.evidence.uniqueness r.coverage
      coverage := r.coverage
      gaps }

/-- For every initial history, state, call, environment input, projection,
inspection, observation, retention limit, result, execution relation,
row predicate and probe relation, interpret joint replies with complete
consumption (no stop). Require inhabited completions, {name}`State.Valid`
for the input, {name}`State.Transfers` for the execution relation and
exact agreement of known readings with the probe relation. Unknown
readings impose no agreement condition. A successful {name}`State.checkJoint`
then gives {name}`CheckResult.Correct` for the unfiltered joint replies and
{name}`State.Valid` for the histories matching both fields. No conclusion
is required for empty completions, invalid inputs, disagreement on known
readings, missing transfer or an invocation error.
Proof sketch: specialize {name}`RowFrontier.checkJoint_history`
and preserve slot validity with {name}`RowFrontier.checkJoint_wellFormed`. -/
theorem State.checkJoint_correct {E α β δ : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq δ] {s : State} {original : E → ND SqliteSystem} (env : Nonempty E)
    (h : s.Valid original) {call : Direct} {inputs : Inputs}
    {p : ReplyProjection α β} {read : RowFrontier.Inspection δ}
    {wanted : β × δ} {limit : Option Nat} {r : CheckResult}
    (ok : s.checkJoint call p read wanted inputs limit = .ok r)
    (run : E → SqliteSystem → ND SystemExecution)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop)
    (probe : E → SqliteSystem → ND δ)
    (known : ∀ i t a, read (t.inspect call.handle) = some a → ∀ b, probe i t b ↔ b = a)
    (transfer : s.Transfers (call.search inputs) run) :
    let step := RowSearch.withProbe (RowSearch.projected p none run permits) probe
    r.Correct wanted (fun i => original i >>= fun t => History.replies (step i t)) ∧
    r.next.Valid (fun i => original i >>= fun t => History.matching (step i t) wanted) := by
  obtain ⟨e, next⟩ := RowFrontier.checkJoint_history (front := s.frontier) env h.1 run
    (call.search inputs) p none wanted limit permits call.handle read probe known transfer.1 transfer.2
  unfold checkJoint at ok
  cases eq : s.reserve inputs.operation with
  | error err => simp [eq] at ok
  | ok pair =>
    rcases pair with ⟨scope, roots⟩
    simp only [eq] at ok
    cases ok
    exact ⟨⟨e.permitted, e.forbidden, e.unique, e.multiple⟩, next,
      s.frontier.checkJoint_wellFormed _ p none wanted limit call.handle read transfer.2⟩

end Belay.Sqlite.Exploration
