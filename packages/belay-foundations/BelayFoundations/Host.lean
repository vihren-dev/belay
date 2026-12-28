import Init

set_option doc.verso true

/-! The supervisor gives search and validation separate processes. Both receive
the same job and attempt identifiers. Search can propose data, while only
validation can certify the proposition reconstructed from the original job. -/

namespace BelayFoundations.Host

/-- Search enforces the first three ceilings. The supervisor enforces the
remaining two across the attempt. For example, zero nodes permits no expansion. -/
structure Limits where
  /-- Maximum expansions, including expansions that yield no children. -/
  nodes : Nat
  /-- Maximum generated answers, counting even answers discarded by search. -/
  generated : Nat
  /-- Maximum answers from any one expansion. -/
  fanout : Nat
  /-- Wall-clock deadline in milliseconds for search and checking together. -/
  wallMs : Nat
  /-- Per-process-tree memory ceiling in bytes. Use a whole number of pages. -/
  memoryBytes : Nat

/-- Reconstruct the client from these immutable fields, including any external
readings in the starting inputs or event sequence. For example, replay the
recorded arrival time of an order even after restarting the worker. -/
structure Job where
  /-- Registered client build identifier. -/
  build : String
  /-- Model and contract version understood by the client. -/
  contract : String
  /-- Encoded starting state and external inputs. -/
  initial : String
  /-- Session identity for choices and readings. -/
  root : String
  /-- Ordered prefix with original readings. Use an explicit empty encoding. -/
  events : String
  /-- Assumptions on the original origins. -/
  evidence : String
  /-- Which view of the execution to inspect. -/
  observation : String
  /-- Proposition identifier and arguments. -/
  claim : String
  /-- Budgets supplied by the supervisor. -/
  limits : Limits

/-- Cooperative counters. For example, a checker that only replays a witness
can use the all-zero default when it does no search. -/
structure Usage where
  /-- Nodes expanded. -/
  nodes : Nat := 0
  /-- Answers generated. -/
  generated : Nat := 0
  /-- Largest number of answers generated for one node. -/
  fanout : Nat := 0

/-- Search can propose data or explain a suspension. For example, return
{lean}`Proposal.candidate "origin=7"` to request independent replay. -/
inductive Proposal where
  /-- An opaque witness or certificate. Never evaluate this as code. -/
  | candidate (data : String)
  /-- A suspension reason, such as a generation limit. -/
  | unknown (reason : String)

/-- Bind validation to the original proposition, including its inputs and
evidence. For example, {lean}`Checked.yes "replayed" True.intro` certifies
the trivial proposition. Use unknown if validation fails. -/
inductive Checked (claim : Prop) where
  /-- Evidence for the exact proposition, with an explanatory summary. -/
  | yes (summary : String) (proof : claim)
  /-- A refutation of the exact proposition, with an explanatory summary. -/
  | no (summary : String) (proof : ¬ claim)
  /-- Unsupported or inconclusive validation. -/
  | unknown (reason : String)

/-- A decoded supervisor envelope for one phase. The identifiers bind the
reply to the active job and attempt. Only validation receives candidate data. -/
private structure Request where
  stage : String
  identity : String
  attempt : String
  job : Job
  candidate : String

/-- Decode exactly one versioned request with all five numeric budgets.
A malformed frame yields no request, so no client callback can run. -/
private def parse (message : String) : Option Request := do
  let ["belay-host/1", stage, identity, attempt, build, contract, initial, root,
       events, evidence, observation, claim, nodes, generated, fanout, wall, memory,
       candidate, ""] := message.splitOn "\n" | none
  let limits : Limits := ⟨← nodes.toNat?, ← generated.toNat?, ← fanout.toNat?,
                           ← wall.toNat?, ← memory.toNat?⟩
  let job : Job := ⟨build, contract, initial, root, events, evidence, observation, claim, limits⟩
  return ⟨stage, identity, attempt, job, candidate⟩

/-- Echo the request identifiers and report all cooperative counters before
the status and payload. The supervisor checks this frame after process exit. -/
private def reply (r : Request) (u : Usage) (status payload : String) : String :=
  String.intercalate "\n" ["belay-host/1", r.stage, r.identity, r.attempt, toString u.nodes,
    toString u.generated, toString u.fanout, status, payload, ""]

/-- Process one bounded search request from the trusted supervisor. For example,
pass a function that decodes the event list, runs a finite finder and emits
an origin identifier. Malformed envelopes produce no valid response. -/
def search (run : Job → Usage × Proposal) (message : String) : String := Id.run do
  let some r := parse message | return ""
  unless r.stage == "search" && r.candidate.isEmpty do return ""
  let (usage, result) := run r.job
  match result with
  | .candidate data => return reply r usage "candidate" data
  | .unknown reason => return reply r usage "unknown" reason

/-- Process a bounded validation request. The supervisor chooses the checker.
For example, decode an origin and prove the requested observation after replay.
The candidate cannot select the proposition, job or attempt that gets reported. -/
def check (claim : Job → Prop)
    (validate : (j : Job) → String → Usage × Checked (claim j))
    (message : String) : String := Id.run do
  let some r := parse message | return ""
  unless r.stage == "check" && !r.candidate.isEmpty do return ""
  let (usage, result) := validate r.job r.candidate
  match result with
  | .yes summary _ => return reply r usage "yes" summary
  | .no summary _ => return reply r usage "no" summary
  | .unknown reason => return reply r usage "unknown" reason

/-- Serve one trusted, size-bounded request on standard input. For example,
pass {name}`search` applied to a worker callback as the executable entry point. -/
def serve (handle : String → String) : IO Unit := do
  let message ← (← IO.getStdin).readToEnd
  (← IO.getStdout).putStr (handle message)

end BelayFoundations.Host
