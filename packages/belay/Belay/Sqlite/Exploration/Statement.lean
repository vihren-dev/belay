module

public import Belay.Sqlite.Exploration.Inspection
import all Belay.Sqlite.Exploration.State
import all Belay.Sqlite.Exploration.Inspection

public section

set_option doc.verso true

/-! Complete SQL interactions. Keep each reply paired with its own
successor before comparing it with the requested observation. -/

namespace Belay.Sqlite.Exploration

open Belay.Sqlite.Model

/-- Observe a completed statement on a connection. A SQL failure
is a reply even when the caller expected a success. -/
inductive SqlReply where
  /-- All delivered rows, followed by DONE. -/
  | rows (values : List ResultRow)
  /-- A row delivery stopped by the caller before DONE. -/
  | prefix (values : List ResultRow)
  /-- A non-query completion and its change count. -/
  | done (changes : Nat)
  /-- A terminal SQLite result code without preceding rows. -/
  | error (code : Nat)
  deriving DecidableEq, Repr

/-- Observe every row and keep the distinction between an exhausted
cursor and a prefix of exactly the same length. -/
def SqlReply.projection : ReplyProjection ResultRow SqlReply where
  project := id
  rows d := if d.exhausted then .rows d.rows else .prefix d.rows
  decode
    | .rows xs => ⟨xs, true⟩
    | .prefix xs => ⟨xs, false⟩
    | .done _ | .error _ => ⟨[], false⟩
  recover := by rintro ⟨xs, _ | _⟩ <;> rfl
  done := .done
  error := .error

/-- Supply a logical invocation identity and the external clock for a
statement. Omission leaves a demanded clock reading unknown. -/
structure Inputs where
  /-- Reserve a caller identity, or allocate one within the history. -/
  operation : Option Nat := none
  /-- Supply statement readings in the model's Julian-day millisecond format. -/
  clock : Option Clock := none
  /-- Index of this statement within the supplied clock. -/
  index : Nat := 0

/-- A direct call on one open connection. Handle zero is the default
created by {name}`start`. -/
structure Direct where
  /-- Parsed SQL for one statement. -/
  sql : Syntax.Statement
  /-- Target open connection. -/
  handle : Int := 0
  /-- Bound values in parameter order. -/
  params : List Value := []
  /-- Resolution profile and execution mode. -/
  context : ResolveContext := ⟨.pinned, .execution⟩

/-- Run one complete statement on each compact input. The model's
ordinary expansion allowance applies to point and layout searches. -/
def Direct.search (call : Direct) (inputs : Inputs) (c : RowCandidate) : RowSearch :=
  c.search call.handle none call.context inputs.clock inputs.index call.sql call.params
    Resolved.expressionListingBudget

/-- Preserve the first earlier loss, followed by current restrictions.
A predicate result may certify a sample without listing all replies. -/
private def State.reasons (s : State) (op : Option Nat) (r : RowFrontier.Result β)
    (handle : Option Int := none) : List Gap :=
  let target := handle.map (fun h => s!"handle {h}") |>.getD "the scheduled operation"
  let current := if s.frontier.slots.isEmpty then
      [Gap.mk .missingState op s!"No compatible state for {target}. Restore an earlier state."]
    else r.searches.filterMap fun result =>
      if result.covered then none
      else
        let cause := result.gap.getD "The result lists only a sample of orders."
        some (Gap.mk .incompleteObservation op
          s!"Incomplete search for {target}. {cause} Check inputs and supported operations.")
  let lost := if r.coverage.observations && !r.coverage.successors then
      [Gap.mk .searchLimit op s!"Lost successors for {target}. Increase the matching state limit."]
    else []
  s.firstGap.toList ++ current ++ lost

/-- Reserve the invocation once, then compare any whole-statement
search against the original observations before filtering. -/
private def State.checkSearch [DecidableEq α] [DecidableEq β] (s : State)
    (search : RowCandidate → RowSearch) (p : ReplyProjection α β) (wanted : β)
    (inputs : Inputs) (maxCandidates : Option Nat) (handle : Option Int := none) : Except ExplorationError CheckResult :=
  match s.reserve inputs.operation with
  | .error e => .error e
  | .ok (_, roots) =>
    let r := s.frontier.check search p none wanted maxCandidates
    let gaps := s.reasons inputs.operation r handle
    .ok {
      next := ⟨r.next, roots, gaps.head?⟩
      conformance := r.evidence.conformance r.coverage
      uniqueness := r.evidence.uniqueness r.coverage
      coverage := r.coverage
      gaps }

/-- Check any complete projection against one direct execution.
For example, project only the first column by changing the row
projection and its encoding. The retention limit applies after
computing the current verdicts. -/
def State.checkDirect [DecidableEq α] [DecidableEq β] (s : State) (call : Direct)
    (p : ReplyProjection α β) (wanted : β) (inputs : Inputs := {})
    (maxCandidates : Option Nat := none) : Except ExplorationError CheckResult :=
  s.checkSearch (call.search inputs) p wanted inputs maxCandidates (some call.handle)

/-- Check one complete statement on connection zero with all result
columns. Pass the returned state to the next call. For example, an
observed row in a copied table can constrain later rowid lookups. -/
def State.check (s : State) (sql : Syntax.Statement) (wanted : SqlReply)
    (inputs : Inputs := {}) (params : List Value := []) (maxCandidates : Option Nat := none) :=
  s.checkDirect { sql, params } SqlReply.projection wanted inputs maxCandidates

end Belay.Sqlite.Exploration
