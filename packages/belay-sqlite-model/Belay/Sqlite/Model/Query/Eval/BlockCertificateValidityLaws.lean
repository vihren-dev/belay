module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid

public section

set_option doc.verso true

/-!
# The validity of a certificate as a proposition

The requirements of a valid certificate, stated as propositions over the parts of the certificate,
and the proofs that the checks of {name}`Belay.Sqlite.Model.Resolved.BlockCertificate.valid`
decide them. So a change to a check cannot change the requirements without a failing proof.
-/

namespace Belay.Sqlite.Model.Resolved

/-- {lit}`value` is a member of the extremum class of {lit}`call` over the rows of a group: the call
is {lit}`min` or {lit}`max` with some operand and collation, the value is not NULL, it compares
equal to the result of the call under that collation, and it is the value of the operand on some
row of the group. For every other call, no value is a member. -/
def Aggregate.ExtremumMember (context : EvalContext) (group : List (List Value)) (value : Value)
    (call : Aggregate) : Prop :=
  ∃ operand collation, (call = .min operand collation ∨ call = .max operand collation) ∧
    value.isNull = false ∧ collation.compare value (call.eval context group) = .eq ∧
    value ∈ group.map (operand.eval context)

/-- For every context, group, value and call: {name}`Aggregate.extremumMember` is true exactly when
{name}`Aggregate.ExtremumMember` holds. Proof sketch: by cases on the call. -/
theorem Aggregate.extremumMember_iff (context : EvalContext) (group : List (List Value))
    (value : Value) (call : Aggregate) :
    call.extremumMember context group value = true ↔ call.ExtremumMember context group value := by
  cases call <;> simp [Aggregate.extremumMember, Aggregate.ExtremumMember, and_assoc]

/-- A choice of {lit}`call` over the rows of a group is valid:
- if the choice has an arrangement, it is a permutation of the rows of the group;
- if the choice has a member, it is in the extremum class of the call
  ({name}`Aggregate.ExtremumMember`).
A choice without an arrangement and without a member is valid. -/
def CallChoice.Valid (context : EvalContext) (group : List (List Value)) (call : Aggregate)
    (choice : CallChoice) : Prop :=
  (∀ arranged ∈ choice.rows, arranged.Perm group) ∧
    ∀ value ∈ choice.member, call.ExtremumMember context group value

/-- For every context, group, call and choice: {name}`CallChoice.valid` is true exactly when
{name}`CallChoice.Valid` holds. Proof sketch: each Boolean check of an optional part is the
universal statement over the part. -/
theorem CallChoice.valid_iff (context : EvalContext) (group : List (List Value)) (call : Aggregate)
    (choice : CallChoice) :
    choice.valid context group call = true ↔ choice.Valid context group call := by
  simp [CallChoice.valid, CallChoice.Valid, Aggregate.extremumMember_iff, Option.all_eq_true,
    List.isPerm_iff]

/-- For every query and position: {name}`Query.aggregateColumnAt` gives a call exactly when the
result column at the position is an aggregate column of that call. Proof sketch: by cases on the
column at the position. -/
theorem Query.aggregateColumnAt_eq_some_iff (query : Query) (index : Nat) (call : Aggregate) :
    query.aggregateColumnAt index = some call ↔ query.columns[index]? = some (.aggregate call) := by
  unfold Query.aggregateColumnAt; split <;> simp_all

/-- For every query and position: {name}`Query.scalarColumnAt` is true exactly when the result
column at the position is a scalar column. Proof sketch: by cases on the column at the position;
only a scalar column makes the check true. -/
theorem Query.scalarColumnAt_iff (query : Query) (index : Nat) :
    query.scalarColumnAt index = true ↔
      ∃ expression, query.columns[index]? = some (.scalar expression) := by
  unfold Query.scalarColumnAt; split <;> simp_all

/-- For every query and position: {name}`Query.expressionTermAt` is true exactly when the
{lit}`ORDER BY` term at the position has an expression key. Proof sketch: by cases on the term at
the position; only an expression key makes the check true. -/
theorem Query.expressionTermAt_iff (query : Query) (index : Nat) :
    query.expressionTermAt index = true ↔
      ∃ term expression, query.orderBy[index]? = some term ∧ term.key = .expression expression := by
  unfold Query.expressionTermAt; split <;> simp_all

/-- The choices of a group of an aggregate query are valid for the group:
- each call entry names a call of {name}`Query.aggregates`, and its choice is valid for the call
  ({name}`CallChoice.Valid`);
- each column entry names an aggregate result column of some call, and its choice is valid for
  that call;
- each column row entry names a scalar result column, and its row is a row of the group;
- if the choices have a row for {lit}`HAVING`, the query has {lit}`HAVING` and the row is a row of
  the group;
- each {lit}`ORDER BY` row entry names a term with an expression key, and its row is a row of the
  group. -/
def GroupCertificate.Valid (context : EvalContext) (query : Query) (group : List (List Value))
    (choice : GroupCertificate) : Prop :=
  (∀ entry ∈ choice.calls, entry.1 ∈ query.aggregates ∧ entry.2.Valid context group entry.1) ∧
    (∀ entry ∈ choice.columns, ∃ call, query.columns[entry.1]? = some (.aggregate call) ∧
      entry.2.Valid context group call) ∧
    (∀ entry ∈ choice.columnRows,
      (∃ expression, query.columns[entry.1]? = some (.scalar expression)) ∧ entry.2 ∈ group) ∧
    (∀ row ∈ choice.havingRow, (∃ condition, query.having = some condition) ∧ row ∈ group) ∧
    ∀ entry ∈ choice.orderRows, (∃ term expression, query.orderBy[entry.1]? = some term ∧
      term.key = .expression expression) ∧ entry.2 ∈ group

/-- For every context, query, group and choices: {name}`GroupCertificate.valid` is true exactly
when {name}`GroupCertificate.Valid` holds. Proof sketch: each check of a list of entries is the
universal statement over the entries, with the lemmas of the parts. -/
theorem GroupCertificate.valid_iff (context : EvalContext) (query : Query)
    (group : List (List Value)) (choice : GroupCertificate) :
    choice.valid context query group = true ↔ choice.Valid context query group := by
  simp [GroupCertificate.valid, GroupCertificate.Valid, CallChoice.valid_iff,
    Query.scalarColumnAt_iff, Query.expressionTermAt_iff, Option.all_eq_true,
    Option.isSome_iff_exists, Option.any_eq_true, Query.aggregateColumnAt_eq_some_iff,
    and_assoc]

/-- A certificate is valid for a query over its source rows, with {lit}`kept` the rows that
{lit}`WHERE` keeps ({name}`filtered`):
- each group entry belongs to an aggregate query that is not compound, its key is a group of
  {lit}`kept` ({name}`queryGroups`), and its choices are valid for the group
  ({name}`GroupCertificate.Valid`);
- if the certificate has an arrangement before {lit}`DISTINCT`, the query is a {lit}`SELECT
  DISTINCT` that is not compound, and the arrangement is a permutation of the records of
  {lit}`kept` with the certificate ({name}`records`);
- each arrangement of tie groups is a permutation of some tie group of the sorted records with the
  certificate ({name}`Query.uniqueRecords`, {name}`Query.recordOrder`).
The requirement on a later step uses the earlier choices of the same certificate. The
predicate is decidable by {name}`BlockCertificate.valid`. -/
def BlockCertificate.Valid (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) : Prop :=
  (∀ entry ∈ certificate.groups, query.aggregate = true ∧ query.compound = none ∧
    entry.1 ∈ queryGroups context query (filtered context query rows) ∧
    entry.2.Valid context query entry.1) ∧
  (∀ arranged ∈ certificate.distinct, query.compound = none ∧
    (∃ collations, query.distinct = some collations) ∧
    arranged.Perm (records context query (filtered context query rows) certificate)) ∧
  ∀ arranged ∈ certificate.ties, ∃ tieGroup ∈ Bags.Ranked.tieGroups
    (Bags.Ranked.ties query.recordOrder)
    (Bags.stableSort query.recordOrder (query.uniqueRecords context rows certificate)),
    arranged.Perm tieGroup

/-- For every context, query, source rows and certificate: {name}`BlockCertificate.valid` is true
exactly when {name}`BlockCertificate.Valid` holds. Proof sketch: each check of a part is the
universal statement over its entries; the key of a group is in the groups of the check exactly
when the query is an aggregate query that is not compound and the key is a group. -/
theorem BlockCertificate.valid_iff (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) :
    certificate.valid context query rows = true ↔ certificate.Valid context query rows := by
  simp [BlockCertificate.valid, BlockCertificate.Valid, GroupCertificate.valid_iff,
    Option.all_eq_true, List.isPerm_iff, Option.isSome_iff_exists, Option.isNone_iff_eq_none,
    and_assoc]

/-- {name}`BlockCertificate.Valid` is decided by {name}`BlockCertificate.valid`. -/
instance (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) : Decidable (certificate.Valid context query rows) :=
  decidable_of_iff _ (BlockCertificate.valid_iff context query rows certificate)

/-- For every context, query and source rows, the default certificate is valid. Proof sketch: it
has no entry, so each check is over an empty list or an absent value. -/
theorem BlockCertificate.valid_default (context : EvalContext) (query : Query)
    (rows : List (List Value)) : BlockCertificate.Valid context query rows {} :=
  (BlockCertificate.valid_iff context query rows {}).mp rfl

end Belay.Sqlite.Model.Resolved
