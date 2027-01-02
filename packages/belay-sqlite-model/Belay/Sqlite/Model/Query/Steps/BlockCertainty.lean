module

public import BelaySqliteDomain.Read.Context

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Certificates.Exec
public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import BelaySqliteDomain.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Calm.QueryReadiness
import Belay.Sqlite.Model.Query.Eval.QueryOperations
import Belay.Sqlite.Model.Query.Eval.QueryOutputs

public section

set_option doc.verso true

/-!
# Valid certificates of one query block

A certificate ({name}`Belay.Sqlite.Model.Resolved.BlockCertificate`) is valid for a query, a
context and source rows when each of its choices is one that its step permits on the input that
the step gets in the run of the certificate: an arrangement is a permutation of the list that the
step gets, a member is in its class, and a row is a row of its group. The input of a later step
depends on the earlier choices, so the check follows the run. Each key must name a group of the
run, or a call, a column or a term of the query that can read the choice. The check does not
require that the run reads each entry: for example, a valid row entry of a scalar column has no
effect when {lit}`HAVING` removes its group.
-/

namespace Belay.Sqlite.Model.Resolved

/-- Whether {lit}`value` is a member of the extremum class of a {lit}`min` or {lit}`max` call over
the rows of a group: a value of the operand on a row of the group that is not NULL and compares
equal to the result of the call under the call's collation. Every other call has no such class. -/
def Aggregate.extremumMember (context : EvalContext) (group : List (List Value)) (value : Value) :
    Aggregate → Bool
  | call@(.min operand collation) | call@(.max operand collation) =>
    !value.isNull && collation.compare value (call.eval context group) == .eq &&
      (group.map (operand.eval context)).contains value
  | .countRows | .count _ | .sum _ | .avg _ | .jsonGroupArray .. | .jsonGroupObject ..
  | .groupConcat .. | .total _ => false

/-- Whether a choice of a call over the rows of a group is valid: its arrangement is a permutation
of the rows, and its member is in the extremum class of the call
({name}`Aggregate.extremumMember`). Absent parts are valid. -/
def CallChoice.valid (context : EvalContext) (group : List (List Value)) (call : Aggregate)
    (choice : CallChoice) : Bool :=
  choice.rows.all (·.isPerm group) && choice.member.all (call.extremumMember context group ·)

/-- Whether the column at position {lit}`index` is a scalar result column. -/
def Query.scalarColumnAt (query : Query) (index : Nat) : Bool :=
  match query.columns[index]? with
  | some (.scalar _) => true
  | some (.aggregate _) | none => false

/-- The call of the aggregate result column at position {lit}`index`, or
{lean}`(none : Option Aggregate)` for a scalar column or a position without a column. -/
def Query.aggregateColumnAt (query : Query) (index : Nat) : Option Aggregate :=
  match query.columns[index]? with
  | some (.aggregate call) => some call
  | some (.scalar _) | none => none

/-- Whether the {lit}`ORDER BY` term at position {lit}`index` has an expression key. -/
def Query.expressionTermAt (query : Query) (index : Nat) : Bool :=
  match query.orderBy[index]? with
  | some { key := .expression _, .. } => true
  | some { key := .output _, .. } | none => false

/-- Whether the choices of a group of an aggregate query are valid for the group:
- each call entry names a call of {name}`Query.aggregates`, and its choice is valid
  ({name}`CallChoice.valid`);
- each column entry names an aggregate result column ({name}`Query.aggregateColumnAt`), and its
  choice is valid for its call;
- each row of a column entry is a row of the group, for a scalar result column
  ({name}`Query.scalarColumnAt`);
- the row of {lit}`HAVING` is a row of the group, for a query with {lit}`HAVING`;
- each row of an {lit}`ORDER BY` entry is a row of the group, for a term with an expression key
  ({name}`Query.expressionTermAt`). -/
def GroupCertificate.valid (context : EvalContext) (query : Query) (group : List (List Value))
    (choice : GroupCertificate) : Bool :=
  choice.calls.all (fun (call, callChoice) =>
      query.aggregates.contains call && callChoice.valid context group call) &&
    choice.columns.all (fun (index, callChoice) =>
      (query.aggregateColumnAt index).any (callChoice.valid context group ·)) &&
    choice.columnRows.all (fun (index, row) => query.scalarColumnAt index && group.contains row) &&
    choice.havingRow.all (fun row => query.having.isSome && group.contains row) &&
    choice.orderRows.all (fun (index, row) => query.expressionTermAt index && group.contains row)

/-- Whether a certificate is valid for a query over its source rows, decided along the run of the
certificate:
- each group entry names a group of the run of an aggregate query that is not compound
  ({name}`queryGroups` of the rows that {lit}`WHERE` keeps), and its choices are valid for the
  group ({name}`GroupCertificate.valid`);
- the arrangement before {lit}`DISTINCT`, if present, belongs to a {lit}`SELECT DISTINCT` that is
  not compound, and it is a permutation of the records of the run ({name}`records`);
- each arrangement of tie groups is a permutation of a tie group of the sorted records of the run
  ({name}`Query.uniqueRecords`, {name}`Query.recordOrder`). -/
def BlockCertificate.valid (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) : Bool :=
  let kept := filtered context query rows
  let groups :=
    if query.aggregate && query.compound.isNone then queryGroups context query kept else []
  let sorted := Bags.stableSort query.recordOrder (query.uniqueRecords context rows certificate)
  certificate.groups.all (fun (group, choice) =>
      groups.contains group && choice.valid context query group) &&
    certificate.distinct.all (fun arranged => query.compound.isNone && query.distinct.isSome &&
      arranged.isPerm (records context query kept certificate)) &&
    certificate.ties.all fun arranged =>
      (Bags.Ranked.tieGroups (Bags.Ranked.ties query.recordOrder) sorted).any (arranged.isPerm ·)

/-! Default records and the certainty check for a query block. -/

open Belay.Sqlite.Model.Bags

/-- The records that a block ranks with default group choices and DISTINCT representatives.
Use the block's own records here, including when a compound query contains this block. -/
def Query.defaultBlockRecords (context : EvalContext) (query : Query) (rows : GroupRows) :
    List Record :=
  let found := records context query (filtered context query rows)
  match query.distinct with
  | some cols => distinctRecords cols found
  | none => found

/-- Whether the records and DISTINCT representatives are certain and the window cuts only
groups of equal records. For example, a window that keeps all rows preserves a full tie. -/
def Query.blockCertain (context : EvalContext) (query : Query) (rows : GroupRows) : Bool :=
  query.headCertain context rows && (query.distinctRecordsCertain context rows &&
    Certificates.windowCertain query.offset query.limit (Ranked.rankLists query.recordOrder
      (query.defaultBlockRecords context rows)))

end Belay.Sqlite.Model.Resolved
