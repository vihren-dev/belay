module

public section

set_option doc.verso true

/-! Certainty decisions for equality classes and windows over tie groups. -/

namespace Belay.Sqlite.Model.Certificates

variable {α : Type} [BEq α]

/-- Whether all members of a list are equal: then each arrangement of the list is the list. -/
def allEqual : List α → Bool
  | [] => true
  | a :: rest => rest.all (· == a)

/-- Whether each class of the rows of {lit}`l` under {lit}`same` has one distinct row: for all
rows {lit}`a` and {lit}`b` of {lit}`l`, {lit}`same a b` is {lit}`a == b`. The test compares whole
rows. -/
def classesSingle (same : α → α → Bool) (l : List α) : Bool :=
  l.all fun a => l.all fun b => same a b == (a == b)

/-- Whether OFFSET {lit}`skip` and LIMIT {lit}`keep` give one result over the tie groups
{lit}`gs`: each group that the window cuts has equal rows ({name}`allEqual`). A group with at most
{lit}`skip` rows is skipped. Without a limit, the first group with more rows is cut when
{lit}`skip` is not zero, and the later groups are kept. With a limit, a group is cut when
{lit}`skip` is not zero or the group has more rows than the limit; LIMIT 0 keeps no group. -/
def windowCertain : Nat → Option Nat → List (List α) → Bool
  | _, _, [] => true
  | skip, keep, g :: gs =>
    if g.length ≤ skip then windowCertain (skip - g.length) keep gs
    else match keep with
      | none => skip == 0 || allEqual g
      | some 0 => true
      | some (n + 1) => ((skip == 0 && g.length ≤ n + 1) || allEqual g) &&
          windowCertain 0 (some (n + 1 - min (n + 1) (g.length - skip))) gs

/-!
# A bounded search for a certificate

{lit}`search` tries candidate choices in list order with a Boolean check and stops at the first
choice that passes, at the end of the list, or at a limit on the number of checks. The outcome tells
which of the three occurred ({lit}`SearchOutcome`), so a client can tell a search that stopped at
its limit from a search that tried each candidate. The caller supplies the executable check. -/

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
