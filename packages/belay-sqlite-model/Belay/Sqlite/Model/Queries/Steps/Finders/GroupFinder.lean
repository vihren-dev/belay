import Belay.Sqlite.Model.Queries.Steps.Finders.CallDecoders
import Belay.Sqlite.Model.Queries.Evaluation.BlockCertificateValid
import Belay.Sqlite.Model.Certificates.Finder

set_option doc.verso true

/-!
# Proposals for the choices of one group

The choices of a group of an aggregate query ({lit}`GroupCertificate`) that a finder of a block
proposes: the arrangement of each aggregate result column whose value shows it
({lit}`Query.decodedColumns`), and for each reader, each row of the group or member of an extremum
class ({lit}`Query.readerEdits`). These functions have no law: the Level 1 check checks each
certificate that they help to make.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Certificates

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

/-- The changes of the choices of a group to try, one list for each reader of the query, each
list with no change first:
- the row of {lit}`HAVING`, for a query with {lit}`HAVING`: each row of the group;
- the row of each scalar result column: each row of the group;
- the member of each {lit}`min` or {lit}`max` result column: each member of its extremum class
  ({name}`Aggregate.extremumMember`);
- the row of each {lit}`ORDER BY` term with an expression: each row of the group. -/
def Query.readerEdits (context : EvalContext) (query : Query) (group : List (List Value)) :
    List (List (GroupCertificate → GroupCertificate)) :=
  let rowEdits (edit : List Value → GroupCertificate → GroupCertificate) := id :: group.map edit
  let memberEdits (call : Aggregate) (operand : Expr) (index : Nat) :=
    id :: (((group.map (operand.eval context)).eraseDups.filter
      (call.extremumMember context group ·)).map fun value choice =>
        { choice with columns := (index, { member := some value }) :: choice.columns })
  (if query.having.isSome then [rowEdits fun row choice => { choice with havingRow := some row }]
    else []) ++
  query.columns.zipIdx.filterMap (fun
    | (.scalar _, index) => some (rowEdits fun row choice =>
      { choice with columnRows := (index, row) :: choice.columnRows })
    | (.aggregate call@(.min operand _), index) | (.aggregate call@(.max operand _), index) =>
      some (memberEdits call operand index)
    | (.aggregate _, _) => none) ++
  query.orderBy.zipIdx.filterMap fun (term, index) => match term.key with
    | .expression _ => some (rowEdits fun row choice =>
      { choice with orderRows := (index, row) :: choice.orderRows })
    | .output _ => none

/-- The choices of a group to try: the column choices {lit}`columns`, with each product of one
change of each reader ({name}`Query.readerEdits`). The first is {lit}`columns` with no other
choice. The number of choices is the product of the numbers of changes of the readers. -/
def Query.groupCandidates (context : EvalContext) (query : Query) (group : List (List Value))
    (columns : List (Nat × CallChoice)) : List GroupCertificate :=
  (cartesian (query.readerEdits context group)).map fun edits =>
    edits.foldl (fun choice edit => edit choice) { columns }

end Belay.Sqlite.Model.Resolved
