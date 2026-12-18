module

public section

set_option doc.verso true

/-!
# A bounded search for a certificate

{lit}`search` tries candidate choices in list order with a Boolean check and stops at the first
choice that passes, at the end of the list, or at a limit on the number of checks. The outcome tells
which of the three occurred ({lit}`SearchOutcome`), so a client can tell a search that stopped at
its limit from a search that tried each candidate. The caller supplies the executable check. -/

namespace Belay.Sqlite.Model.Certificates

/-- The outcome of a bounded search over candidates of the type {lit}`C`. -/
inductive SearchOutcome (C : Type) where
  /-- The candidate {lit}`c` passed the check. -/
  | found (c : C)
  /-- Each candidate was checked, and none passed. -/
  | exhausted
  /-- The search used its limit of checks before the end of the candidates. -/
  | stoppedAtLimit
  deriving DecidableEq, Repr

variable {C : Type}

/-- The search for a candidate that passes {lit}`check`, with at most {lit}`limit` checks, over the
candidates in list order. For example, the limit {lean}`2` on three candidates that fail stops at
the limit. -/
def search (check : C → Bool) : (limit : Nat) → List C → SearchOutcome C
  | _, [] => .exhausted
  | 0, _ :: _ => .stoppedAtLimit
  | limit + 1, c :: cs => if check c then .found c else search check limit cs

end Belay.Sqlite.Model.Certificates
