import BelayFoundations.Host

set_option doc.verso true

open BelayFoundations.Host

/-- Reconstruct the ledger from the registered job. Apply recorded deposits in order and deduct the
fee chosen at session start at each step. The two origins pay different fees.
Reversing the deposits can change the result because subtraction saturates. -/
private def replay (j : Job) : Option (List Nat) := do
  guard (j.build == "ledger-v1" && j.contract == "fee" && j.root == "vault"
    && j.evidence == "both" && j.observation == "balances" && j.claim == "sum=17")
  let start ← j.initial.toNat?
  let deposits ← (j.events.splitOn ",").mapM String.toNat?
  return [1, 3].map fun fee => deposits.foldl (fun balance d => balance + d - fee) start

/-- Search both possible fee schedules with {name}`replay` and propose the
balances as untrusted data. Unsupported jobs produce no candidate. -/
private def propose (j : Job) : Usage × Proposal :=
  match replay j with
  | none => ({}, .unknown "unsupported ledger")
  | some balances => ({ nodes := 1, generated := 2, fanout := 2 }, .candidate (toString balances))

/-- The original job must decode and its two final balances must sum to 17.
The proposed balances play no part in selecting this proposition. -/
private def claim (j : Job) : Prop :=
  ((replay j).map List.sum) = some 17

/-- Recompute both balances and reject any candidate that differs. For a
matching candidate, prove or refute {name}`claim` on the original job. -/
private def validate (j : Job) (data : String) : Usage × Checked (claim j) := Id.run do
  let some balances := replay j | return ({}, .unknown "unsupported ledger")
  if data != toString balances then return ({}, .unknown "invalid witness")
  if h : ((replay j).map List.sum) = some 17 then
    return ({}, .yes data h)
  else
    return ({}, .no data h)

/-- Test both registered modes in separate processes to exercise the real wire
format, including revalidation against the original inputs after a kill. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["search"] => serve (search propose)
  | ["check"] => serve (check claim validate)
  | _ => throw <| IO.userError "expected search or check"
