module

import Belay.Sqlite.Model.Query.Finders.CallDecoders
import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Certificates.FinderProposals
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate

public section

set_option doc.verso true

/-!
# Proposals for the choices of one group

The choices of a group of an aggregate query ({lit}`GroupCertificate`) that a finder of a block
proposes: the arrangements of the aggregate result columns that one result row shows
({lit}`Query.decodedColumns`), and for each reader, each row of the group, member of an extremum
class or arrangement of the rows ({lit}`Query.readerEdits`). These functions have no law: the
Level 1 check checks each certificate that they help to make.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The choices of the aggregate result columns of a group that the one result row {lit}`row`
shows: for each aggregate result column whose call has a decoder
({name}`Aggregate.decodeArrangement`) and whose value in {lit}`row` decodes, the arrangement that
the value gives. Use {lean}`(none : Option Value)` for a hidden cell. -/
def Query.decodedRow (context : EvalContext) (query : Query) (group : List (List Value))
    (row : List (Option Value)) : List (Nat × CallChoice) :=
  query.columns.zipIdx.filterMap fun
    | (.aggregate call, index) => (row[index]?.join.bind (call.decodeArrangement context group)).map
        fun arranged => (index, { rows := some arranged })
    | (.scalar _, _) => none

/-- The proposals of the choices of the aggregate result columns of a group, one for each result
row of {lit}`shown` that shows a choice ({name}`Query.decodedRow`), in the order of the rows and
without repeats. The decoder does not know which result row belongs to the group, so it reads
each row in turn, and all columns of a proposal come from the same row. A hidden column
contributes no choice. Supply an empty list when no row is visible. -/
def Query.decodedColumns (context : EvalContext) (query : Query) (group : List (List Value))
    (shown : List (List (Option Value))) : List (List (Nat × CallChoice)) :=
  ((shown.map (query.decodedRow context group)).filter (!·.isEmpty)).eraseDups

/-- The choices of one call over a group to try, the default choice first:
- for {lit}`min` and {lit}`max`: each member of the extremum class
  ({name}`Aggregate.extremumMember`);
- for the calls whose value can depend on the arrangement of the rows ({lit}`group_concat`,
  {lit}`string_agg`, the JSON group aggregates, {lit}`sum`, {lit}`avg` and {lit}`total`): each
  other permutation of the rows of the group;
- for {lit}`count`: no other choice.

The permutations are made only when a search reads them ({name}`Proposals.permutations`). -/
def Aggregate.choices (context : EvalContext) (group : List (List Value)) :
    Aggregate → Proposals CallChoice
  | call@(.min operand _) | call@(.max operand _) =>
    .ofList ({} :: (((group.map (operand.eval context)).eraseDups.filter
      (call.extremumMember context group ·)).map fun value => { member := some value }))
  | .groupConcat .. | .jsonGroupArray .. | .jsonGroupObject .. | .sum _ | .avg _ | .total _ =>
    .cons {} fun _ => (Proposals.permutations group).drop1.map fun rows => { rows := some rows }
  | .countRows | .count _ => .ofList [{}]

/-- The changes of the choices of a group to try, one lazy list for each reader of the query, each
list with no change first:
- the row of {lit}`HAVING`, for a query with {lit}`HAVING`: each row of the group;
- the choice of each call of {lit}`Query.aggregates`: each choice of {name}`Aggregate.choices`;
- the row of each scalar result column: each row of the group;
- the choice of each aggregate result column: each choice of {name}`Aggregate.choices` but the
  default; for a column whose index is in {lit}`decoded`, which a decoder can set, also the
  default choice;
- the row of each {lit}`ORDER BY` term with an expression: each row of the group. -/
def Query.readerEdits (context : EvalContext) (query : Query) (group : List (List Value))
    (decoded : List Nat) : List (Proposals (GroupCertificate → GroupCertificate)) :=
  let rowEdits (edit : List Value → GroupCertificate → GroupCertificate) :=
    Proposals.ofList (id :: group.map edit)
  let callEdits (call : Aggregate) (edit : CallChoice → GroupCertificate → GroupCertificate)
      (withDefault : Bool := false) :=
    let choices := call.choices context group
    .cons id fun _ => ((if withDefault then choices else choices.drop1).map edit)
  (if query.having.isSome then [rowEdits fun row choice => { choice with havingRow := some row }]
    else []) ++
  query.aggregates.eraseDups.map (fun call => callEdits call fun callChoice choice =>
    { choice with calls := (call, callChoice) :: choice.calls }) ++
  query.columns.zipIdx.filterMap (fun
    | (.scalar _, index) => some (rowEdits fun row choice =>
      { choice with columnRows := (index, row) :: choice.columnRows })
    | (.aggregate call, index) => some (callEdits call (withDefault := decoded.contains index)
        fun callChoice choice =>
          { choice with columns := (index, callChoice) :: choice.columns })) ++
  query.orderBy.zipIdx.filterMap fun (term, index) => match term.key with
    | .expression _ => some (rowEdits fun row choice =>
      { choice with orderRows := (index, row) :: choice.orderRows })
    | .output _ => none

/-- The choices of a group to try: each product of one change of each reader
({name}`Query.readerEdits`, with the default choice for each column that {lit}`options` names),
each over each proposal of the column choices of {lit}`options`. The
first choices are the proposals of {lit}`options` with no other change. Use {lean}`[[]]` for
{lit}`options` when no column choice is decoded. The number of choices is the number of proposals
times the product of the numbers of changes of the readers. -/
def Query.groupCandidates (context : EvalContext) (query : Query) (group : List (List Value))
    (options : List (List (Nat × CallChoice))) : Proposals GroupCertificate :=
  let decoded := (options.flatMap (·.map Prod.fst)).eraseDups
  (Proposals.cartesian (query.readerEdits context group decoded)).flatMap fun edits =>
    .ofList (options.map fun columns => edits.foldl (fun choice edit => edit choice) { columns })

end Belay.Sqlite.Model.Resolved
