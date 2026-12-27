module

public import Belay.Sqlite.Exploration.StatementLaws
import all Belay.Sqlite.Exploration.State
import all Belay.Sqlite.Exploration.Inspection
import all Belay.Sqlite.Exploration.Statement

public section

set_option doc.verso true

/-! Share search allowances across all input slots of one invocation.
A branch is an input layout sent to the statement evaluator. One such
call may describe many ordinary outcomes. -/

namespace Belay.Sqlite.Exploration
open Belay.Sqlite.Model

/-- Limit the work for one operation. Omitting a limit adds no
restriction to the underlying model's own expansion allowances. -/
structure Limits where
  /-- Retain at most this many matching successor slots. -/
  maxCandidates : Option Nat := none
  /-- Test at most this many distinct point answers across slots. -/
  maxProbes : Option Nat := none
  /-- Dispatch at most this many input branches, counting failed
  transfers and each branch evaluated during ordinary fallback. -/
  maxBranches : Option Nat := none

/-- Keep the source for transfer proofs and the result for comparison.
Identify refusals separately so that the caller can diagnose exhaustion. -/
structure Scheduled where
  /-- Original candidate before applying the operation. -/
  source : RowCandidate
  /-- All replies returned by the allocated search. -/
  result : RowSearch
  /-- The branch limit prevented dispatch on this input. -/
  refused : Bool

/-- A search receives independent allowances for expansion and probes.
The expansion allowance reserves one extra call for a speculative
transfer. Charge at least one branch even for a fully symbolic copy. -/
abbrev Dispatch := Nat → Nat → RowCandidate → RowSearch

/-- Apply caller limits before dispatch. Reserve one branch for
a transfer that may fall back on the same input. Point probes use
their own cap and can consume the whole branch allowance. -/
def Limits.assign (limits : Limits) (search : Dispatch) (c : RowCandidate) : RowSearch :=
  let defaultCap := Resolved.expressionListingBudget
  match limits.maxBranches with
  | some 0 => { replies := [], gap := some "Branch limit exhausted. Increase maxBranches." }
  | some (n + 1) => search n (min (n + 1) (limits.maxProbes.getD defaultCap)) c
  | none => search defaultCap (limits.maxProbes.getD defaultCap) c

/-- Return unused allowances to the next slot even when all observed
replies on the current slot differ from the requested value. -/
def Limits.remaining (limits : Limits) (work : RowSearchWork) : Limits :=
  { limits with
    maxBranches := limits.maxBranches.map (· - max 1 work.evaluations)
    maxProbes := limits.maxProbes.map (· - work.probes) }

/-- Record one result in reverse order and debit its actual work. -/
private def Limits.append (search : Dispatch) (acc : Limits × List Scheduled)
    (c : RowCandidate) : Limits × List Scheduled :=
  let r := acc.1.assign search c
  (acc.1.remaining r.work, ⟨c, r, acc.1.maxBranches == some 0⟩ :: acc.2)

/-- Evaluate in input order. Include refused slots explicitly so
that complete coverage requires a result for each original slot. -/
def Limits.schedule (limits : Limits) (search : Dispatch)
    (slots : List RowCandidate) : List Scheduled :=
  (slots.foldl (append search) (limits, [])).2.reverse

/-- Pass the two allowances separately so that skipping a point probe
does not rule out ordinary execution of a small layout product. -/
def Direct.dispatch (call : Direct) (inputs : Inputs) : Dispatch :=
  fun layouts probes c => c.search call.handle none call.context inputs.clock inputs.index
    call.sql call.params layouts probes

/-- Check a complete direct interaction with an operation-wide dispatch
allowance. Exhaustion leaves a gap, even if a known answer was matched. -/
def State.checkLimited [DecidableEq α] [DecidableEq β] (s : State)
    (call : Direct) (p : ReplyProjection α β) (wanted : β)
    (inputs : Inputs) (limits : Limits) : Except ExplorationError CheckResult :=
  match s.reserve inputs.operation with
  | .error e => .error e
  | .ok (_, roots) =>
    let entries := limits.schedule (call.dispatch inputs) s.frontier.slots
    let r := s.frontier.compareResults (entries.map Scheduled.result) p none wanted limits.maxCandidates
    let evaluated := entries.filterMap fun e => if e.refused then none else some e.result
    let gaps := s.reasons inputs.operation { r with searches := evaluated }
    let gaps := if entries.any (·.refused) then
        gaps ++ [Gap.mk .searchLimit inputs.operation
          "Input branches were omitted. Retry with a higher branch limit."]
      else gaps
    .ok {
      next := ⟨r.next, roots, gaps.head?⟩
      conformance := r.evidence.conformance r.coverage
      uniqueness := r.evidence.uniqueness r.coverage
      coverage := r.coverage
      gaps }

end Belay.Sqlite.Exploration
