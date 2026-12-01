import Belay.Sqlite.Model.Shared.Resolved.ResolvedExprForm
import Belay.Sqlite.Model.Bags.TieGroups

set_option doc.verso true

/-!
# The certificate of one query block

The list evaluator of a query block makes a choice at each step that reads a list in an order
that SQLite does not fix. A certificate holds these choices as finite data. The evaluator takes
the certificate as an argument, and the default certificate {lit}`{}` gives the rows, faults and
flags of the evaluator without a choice: the scan order, the first row, the stable sort.

Each field is optional or a list of keyed entries, and a missing entry stands for the default
choice. So a certificate names only the choices that differ from the default, and a later field,
for example the certificates of the subqueries of a block, does not change the users of the
present fields. The key of a group is the list of its rows in the order that the evaluator lists
them ({lit}`queryGroups`), so an entry applies only to a group with exactly these rows in this
order. The key of a call is the call, and the key of a reader is the position of its result column
or {lit}`ORDER BY` term in the query.
-/

namespace Belay.Sqlite.Model.Resolved

/-- A result row with its sort values. -/
abbrev Record := List Value × List Value

/-- The choice of one aggregate call over the rows of its group.

For example, {lean}`({ rows := some [[.integer 2], [.integer 1]] } : CallChoice)` makes
{lit}`group_concat` read the second row first. When the call does not need a choice, use
{lean}`({} : CallChoice)`. -/
structure CallChoice where
  /-- The arrangement of the rows of the group that the call reads (P4), or
  {lean}`(none : Option (List (List Value)))` for the rows in the order of the group. -/
  rows : Option (List (List Value)) := none
  /-- The value of a {lit}`min` or {lit}`max` call: a member of the class of values that compare
  equal to the extremum (P5), or {lean}`(none : Option Value)` for the first member of the class
  in the arrangement. -/
  member : Option Value := none
  deriving Repr, DecidableEq

/-- The rows that a call reads: the arrangement of the choice, or the rows of the group. -/
def CallChoice.arrange (choice : CallChoice) (rows : List (List Value)) : List (List Value) :=
  choice.rows.getD rows

/-- The value that a {lit}`min` or {lit}`max` call gives: the member of the choice, or the
extremum {lit}`value` of the arrangement. -/
def CallChoice.pick (choice : CallChoice) (value : Value) : Value :=
  choice.member.getD value

/-- For every list of rows, the default choice reads the rows of the group. Proof sketch: the
choice has no arrangement, so {name}`Option.getD` gives the rows by reduction. -/
@[simp] theorem CallChoice.arrange_default (rows : List (List Value)) :
    CallChoice.arrange {} rows = rows := rfl

/-- For every value, the default choice gives the extremum of the arrangement. Proof sketch: the
choice has no member, so {name}`Option.getD` gives the value by reduction. -/
@[simp] theorem CallChoice.pick_default (value : Value) : CallChoice.pick {} value = value := rfl

/-- The choices of one group of an aggregate query: the choice of each aggregate call, and the
row of the group that each reader of D2 reads (P6). A reader without an entry reads the row of the
evaluator: the row of the deciding call ({lit}`Query.groupRow`), or the first row of the group
for a column of {lit}`Query.firstRowColumns`. Use {lean}`({} : GroupCertificate)` for the default
of each choice. -/
structure GroupCertificate where
  /-- The choice of each call of {lit}`Query.aggregates`, the calls that the expressions name,
  keyed by the call. -/
  calls : List (Aggregate × CallChoice) := []
  /-- The choice of each aggregate result column, keyed by the position of the column. -/
  columns : List (Nat × CallChoice) := []
  /-- The row that each scalar result column reads, keyed by the position of the column. -/
  columnRows : List (Nat × List Value) := []
  /-- The row that the {lit}`HAVING` condition reads. -/
  havingRow : Option (List Value) := none
  /-- The row that each {lit}`ORDER BY` term with an expression reads, keyed by the position of
  the term. -/
  orderRows : List (Nat × List Value) := []
  deriving Repr, DecidableEq

/-- The choice of a call that the expressions of the query name. -/
def GroupCertificate.call (choice : GroupCertificate) (call : Aggregate) : CallChoice :=
  (choice.calls.lookup call).getD {}

/-- The choice of the aggregate result column at position {lit}`index`. -/
def GroupCertificate.columnCall (choice : GroupCertificate) (index : Nat) : CallChoice :=
  (choice.columns.lookup index).getD {}

/-- The row that the scalar result column at position {lit}`index` reads; {lit}`row` without an
entry. -/
def GroupCertificate.columnRow (choice : GroupCertificate) (index : Nat) (row : List Value) :
    List Value :=
  (choice.columnRows.lookup index).getD row

/-- The row that {lit}`HAVING` reads; {lit}`row` without an entry. -/
def GroupCertificate.havingRowOr (choice : GroupCertificate) (row : List Value) : List Value :=
  choice.havingRow.getD row

/-- The row that the {lit}`ORDER BY` term at position {lit}`index` reads; {lit}`row` without an
entry. -/
def GroupCertificate.orderRow (choice : GroupCertificate) (index : Nat) (row : List Value) :
    List Value :=
  (choice.orderRows.lookup index).getD row

/-- For every call, the default group certificate gives the default choice. Proof sketch: the
lookup in the empty list of entries gives no entry, so the default is used by reduction. -/
@[simp] theorem GroupCertificate.call_default (call : Aggregate) :
    GroupCertificate.call {} call = {} := rfl

/-- For every position, the default group certificate gives the default choice. Proof sketch: the
lookup in the empty list of entries gives no entry, so the default is used by reduction. -/
@[simp] theorem GroupCertificate.columnCall_default (index : Nat) :
    GroupCertificate.columnCall {} index = {} := rfl

/-- For every position and row, the default group certificate reads the row of the evaluator.
Proof sketch: the lookup in the empty list of entries gives no entry, so the row is used by
reduction. -/
@[simp] theorem GroupCertificate.columnRow_default (index : Nat) (row : List Value) :
    GroupCertificate.columnRow {} index row = row := rfl

/-- For every row, the default group certificate reads the row of the evaluator for HAVING. Proof
sketch: the certificate has no row for {lit}`HAVING`, so the row is used by reduction. -/
@[simp] theorem GroupCertificate.havingRowOr_default (row : List Value) :
    GroupCertificate.havingRowOr {} row = row := rfl

/-- For every position and row, the default group certificate reads the row of the evaluator.
Proof sketch: the lookup in the empty list of entries gives no entry, so the row is used by
reduction. -/
@[simp] theorem GroupCertificate.orderRow_default (index : Nat) (row : List Value) :
    GroupCertificate.orderRow {} index row = row := rfl

/-- The certificate of one query block without a subquery: each choice that a step of the block
makes over a list that SQLite does not order (ADR 0035, D1, D4).

The order inside a tie group of the result (P8) is not a separate choice of a certificate: a
ranked result keeps each tie group as a bag. An arrangement of {lit}`ties` also sets that order, and
it can change which rows {lit}`OFFSET` and {lit}`LIMIT` take. Two certificates give the same ranked
result when their results have the same rows in each tie group. When the user does not need a
choice, use {lean}`({} : BlockCertificate)`, which gives the sample. -/
structure BlockCertificate where
  /-- The choices of each group of an aggregate query, keyed by the rows of the group as the
  evaluator lists them ({lit}`queryGroups`). -/
  groups : List (List (List Value) × GroupCertificate) := []
  /-- The arrangement of the records before {lit}`SELECT DISTINCT` keeps the first record of
  each class (P2), or {lean}`(none : Option (List Record))` for the records in the order of the
  evaluator. -/
  distinct : Option (List Record) := none
  /-- Arrangements of tie groups of the sorted records, before {lit}`OFFSET` and {lit}`LIMIT`
  take their rows (P1). Each entry replaces the tie group of which it is a permutation. -/
  ties : List (List Record) := []
  deriving Repr, DecidableEq

/-- The default certificate has no choices: each group has its default choices, the records
stay in the order of the evaluator before {lit}`SELECT DISTINCT`, and no tie group is
rearranged. -/
instance : Inhabited BlockCertificate := ⟨{}⟩

/-- The choices of the group with the rows {lit}`group`, or the default choices without an
entry. -/
def BlockCertificate.group (certificate : BlockCertificate) (group : List (List Value)) :
    GroupCertificate :=
  (certificate.groups.lookup group).getD {}

/-- For every group, the default certificate gives the default choices. Proof sketch: the lookup
in the empty list of groups gives no entry, so the default choices are used by reduction. -/
@[simp] theorem BlockCertificate.group_default (group : List (List Value)) :
    BlockCertificate.group {} group = {} := rfl

/-- The sorted records with each tie group arranged as {lit}`ties` gives: each tie group of
{lit}`sorted` under {lit}`tie` ({name}`Bags.Ranked.tieGroups`) is replaced by the first entry of
{lit}`ties` that is a permutation of it, if one exists. Without entries the records stay as they
are. -/
def arrangeTies (tie : Record → Record → Bool) : List (List Record) → List Record → List Record
  | [], sorted => sorted
  | ties@(_ :: _), sorted => ((Bags.Ranked.tieGroups tie sorted).map fun group =>
      (ties.find? (·.isPerm group)).getD group).flatten

/-- For every tie relation, the records without an arrangement stay as they are. Proof sketch:
the first case of {name}`arrangeTies` gives the records by reduction. -/
@[simp] theorem arrangeTies_nil (tie : Record → Record → Bool) (sorted : List Record) :
    arrangeTies tie [] sorted = sorted := rfl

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
