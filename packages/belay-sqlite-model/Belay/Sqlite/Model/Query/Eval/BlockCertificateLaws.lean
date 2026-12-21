module

import Belay.Sqlite.Model.Bags.TieGroupsLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate

public section

set_option doc.verso true

/-!
# Laws of the certificate of one query block

The default choices of a certificate ({name}`Belay.Sqlite.Model.Resolved.BlockCertificate`) give
the rows, the values and the records of the evaluator without a choice, by reduction, and the
arrangement of the tie groups is a concatenation of tie groups. The definitions are in
{lit}`BlockCertificate.lean`, which has no theorems, so that a run reads them without these
proofs.
-/

namespace Belay.Sqlite.Model.Resolved

/-- For every list of rows, the default choice reads the rows of the group. Proof sketch: the
choice has no arrangement, so {name}`Option.getD` gives the rows by reduction. -/
@[simp] theorem CallChoice.arrange_default (rows : List (List Value)) :
    CallChoice.arrange {} rows = rows := by rfl

/-- For every value, the default choice gives the extremum of the arrangement. Proof sketch: the
choice has no member, so {name}`Option.getD` gives the value by reduction. -/
@[simp] theorem CallChoice.pick_default (value : Value) : CallChoice.pick {} value = value := by rfl

/-- For every call, the default group certificate gives the default choice. Proof sketch: the
lookup in the empty list of entries gives no entry, so the default is used by reduction. -/
@[simp] theorem GroupCertificate.call_default (call : Aggregate) :
    GroupCertificate.call {} call = {} := by rfl

/-- For every position, the default group certificate gives the default choice. Proof sketch: the
lookup in the empty list of entries gives no entry, so the default is used by reduction. -/
@[simp] theorem GroupCertificate.columnCall_default (index : Nat) :
    GroupCertificate.columnCall {} index = {} := by rfl

/-- For every position and row, the default group certificate reads the row of the evaluator.
Proof sketch: the lookup in the empty list of entries gives no entry, so the row is used by
reduction. -/
@[simp] theorem GroupCertificate.columnRow_default (index : Nat) (row : List Value) :
    GroupCertificate.columnRow {} index row = row := by rfl

/-- For every row, the default group certificate reads the row of the evaluator for HAVING. Proof
sketch: the certificate has no row for {lit}`HAVING`, so the row is used by reduction. -/
@[simp] theorem GroupCertificate.havingRowOr_default (row : List Value) :
    GroupCertificate.havingRowOr {} row = row := by rfl

/-- For every position and row, the default group certificate reads the row of the evaluator.
Proof sketch: the lookup in the empty list of entries gives no entry, so the row is used by
reduction. -/
@[simp] theorem GroupCertificate.orderRow_default (index : Nat) (row : List Value) :
    GroupCertificate.orderRow {} index row = row := by rfl

/-- For every group, the default certificate gives the default choices. Proof sketch: the lookup
in the empty list of groups gives no entry, so the default choices are used by reduction. -/
@[simp] theorem BlockCertificate.group_default (group : List (List Value)) :
    BlockCertificate.group {} group = {} := by rfl

/-- For every tie relation, the records without an arrangement stay as they are. Proof sketch:
the first case of {name}`arrangeTies` gives the records by reduction. -/
@[simp] theorem arrangeTies_nil (tie : Record → Record → Bool) (sorted : List Record) :
    arrangeTies tie [] sorted = sorted := by rfl

/-- For every tie relation, list of arrangements and records: the arranged records are the tie
groups of the records, each replaced by the first arrangement that is a permutation of it, in the
order of the groups. This holds also without arrangements. Proof sketch: without arrangements,
each group stays, and the concatenation of the tie groups is the list
({name}`Bags.Ranked.flatten_tieGroups`). -/
theorem arrangeTies_eq (tie : Record → Record → Bool) (ties : List (List Record))
    (sorted : List Record) :
    arrangeTies tie ties sorted = ((Bags.Ranked.tieGroups tie sorted).map fun group =>
      (ties.find? (·.isPerm group)).getD group).flatten := by
  cases ties with
  | nil => simp [arrangeTies, Bags.Ranked.flatten_tieGroups]
  | cons _ _ => rfl

end Belay.Sqlite.Model.Resolved
