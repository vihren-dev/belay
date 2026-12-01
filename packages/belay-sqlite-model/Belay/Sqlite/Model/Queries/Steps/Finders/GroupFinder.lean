import Belay.Sqlite.Model.Queries.Steps.Finders.CallDecoders
import Belay.Sqlite.Model.Queries.Evaluation.BlockCertificateValid
import Belay.Sqlite.Model.Certificates.Finder
import Belay.Sqlite.Model.Bags.ForallArrange

set_option doc.verso true

/-!
# Proposals for the choices of one group

The choices of a group of an aggregate query ({lit}`GroupCertificate`) that a finder of a block
proposes: the arrangement of each aggregate result column whose value shows it
({lit}`Query.decodedColumns`), and for each reader, each row of the group, member of an extremum
class or arrangement of the rows ({lit}`Query.readerEdits`). These functions have no law: the
Level 1 check checks each certificate that they help to make.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The choices of the aggregate result columns of a group that the result rows {lit}`shown` show:
for each aggregate result column whose call has a decoder ({name}`Aggregate.decodeArrangement`),
the arrangement that the value of the column in the first result row that decodes gives. The
decoder does not know which result row belongs to the group, so it tries each row in order. -/
def Query.decodedColumns (context : EvalContext) (query : Query) (group : List (List Value))
    (shown : List (List Value)) : List (Nat × CallChoice) :=
  query.columns.zipIdx.filterMap fun
    | (.aggregate call, index) =>
      (shown.findSome? fun row => row[index]?.bind (call.decodeArrangement context group)).map
        fun arranged => (index, { rows := some arranged })
    | (.scalar _, _) => none

/-- The choices of one call over a group to try, the default choice first:
- for {lit}`min` and {lit}`max`: each member of the extremum class
  ({name}`Aggregate.extremumMember`);
- for the calls whose value can depend on the arrangement of the rows ({lit}`group_concat`,
  {lit}`string_agg`, the JSON group aggregates, {lit}`sum`, {lit}`avg` and {lit}`total`): each
  other permutation of the rows of the group;
- for {lit}`count`: no other choice. -/
def Aggregate.choices (context : EvalContext) (group : List (List Value)) :
    Aggregate → List CallChoice
  | call@(.min operand _) | call@(.max operand _) =>
    {} :: (((group.map (operand.eval context)).eraseDups.filter
      (call.extremumMember context group ·)).map fun value => { member := some value })
  | .groupConcat .. | .jsonGroupArray .. | .jsonGroupObject .. | .sum _ | .avg _ | .total _ =>
    {} :: (permutationsOf group).tail.map fun rows => { rows := some rows }
  | .countRows | .count _ => [{}]

/-- The changes of the choices of a group to try, one list for each reader of the query, each
list with no change first:
- the row of {lit}`HAVING`, for a query with {lit}`HAVING`: each row of the group;
- the choice of each call of {lit}`Query.aggregates`: each choice of {name}`Aggregate.choices`;
- the row of each scalar result column: each row of the group;
- the choice of each aggregate result column that {lit}`columns` does not name: each choice of
  {name}`Aggregate.choices`;
- the row of each {lit}`ORDER BY` term with an expression: each row of the group. -/
def Query.readerEdits (context : EvalContext) (query : Query) (group : List (List Value))
    (columns : List (Nat × CallChoice)) : List (List (GroupCertificate → GroupCertificate)) :=
  let rowEdits (edit : List Value → GroupCertificate → GroupCertificate) := id :: group.map edit
  let callEdits (call : Aggregate) (edit : CallChoice → GroupCertificate → GroupCertificate) :=
    id :: ((call.choices context group).tail.map edit)
  (if query.having.isSome then [rowEdits fun row choice => { choice with havingRow := some row }]
    else []) ++
  query.aggregates.eraseDups.map (fun call => callEdits call fun callChoice choice =>
    { choice with calls := (call, callChoice) :: choice.calls }) ++
  query.columns.zipIdx.filterMap (fun
    | (.scalar _, index) => some (rowEdits fun row choice =>
      { choice with columnRows := (index, row) :: choice.columnRows })
    | (.aggregate call, index) => if (columns.lookup index).isSome then none else
      some (callEdits call fun callChoice choice =>
        { choice with columns := (index, callChoice) :: choice.columns })) ++
  query.orderBy.zipIdx.filterMap fun (term, index) => match term.key with
    | .expression _ => some (rowEdits fun row choice =>
      { choice with orderRows := (index, row) :: choice.orderRows })
    | .output _ => none

/-- The choices of a group to try: the column choices {lit}`columns`, with each product of one
change of each reader ({name}`Query.readerEdits`). The first is {lit}`columns` with no other
choice. The number of choices is the product of the numbers of changes of the readers. -/
def Query.groupCandidates (context : EvalContext) (query : Query) (group : List (List Value))
    (columns : List (Nat × CallChoice)) : List GroupCertificate :=
  (cartesian (query.readerEdits context group columns)).map fun edits =>
    edits.foldl (fun choice edit => edit choice) { columns }

end Belay.Sqlite.Model.Resolved
