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

end Belay.Sqlite.Model.Certificates
