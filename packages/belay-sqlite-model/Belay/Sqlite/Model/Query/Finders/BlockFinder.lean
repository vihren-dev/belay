module

public import Belay.Sqlite.Model.Query.RowOrder
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Certificates.Exec
public import Belay.Sqlite.Model.Certificates.FinderProposals
public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import Belay.Sqlite.Model.Query.Eval.PossibleSources
import Belay.Sqlite.Model.Query.Eval.QueryOperations
import Belay.Sqlite.Model.Query.Eval.QueryOutputs
import Belay.Sqlite.Model.Query.Steps.BlockCertainty
import Belay.Sqlite.Model.Query.Steps.PermittedRun

public section

set_option doc.verso true

/-!
# Decoders of the arrangement of the text aggregates

The value of {lit}`group_concat`, {lit}`string_agg`, {lit}`json_group_array` and
{lit}`json_group_object` is a text that shows the arrangement of the rows of its group: each row
adds a piece, and each piece but the first comes after a separator (ADR 0035, D7; the
membership-check record, 2a). {lit}`Aggregate.decodeArrangement` reads an arrangement of the rows
from such a value. A decoder has no law, and no theorem reads it: the Level 1 check
({lit}`Query.checkOn`, {lit}`LinkedRoot.check`) checks each certificate that it helps to make. So an
error here can lose a certificate, and it cannot make a result permitted that is not.
The value of {lit}`jsonb_group_array` and {lit}`jsonb_group_object` is the JSONB of such a text;
the decoder reads the text back from the JSONB ({lit}`Json.readBlob`, {lit}`Json.renderNode`).
-/

namespace Belay.Sqlite.Model.Resolved

/-- How the text value of a call is made from the rows of its group, in their arrangement: the
bytes {lit}`start`, then the piece of each row that has one, each piece but the first after the
separator of its row, then the bytes {lit}`stop`. A row without a piece adds nothing, also no
separator. -/
structure TextLayout where
  /-- The bytes before the first piece. -/
  start : List UInt8
  /-- The bytes after the last piece. -/
  stop : List UInt8
  /-- The piece of a row, or {lean}`(none : Option (List UInt8))` for a row that adds nothing. -/
  piece : List Value → Option (List UInt8)
  /-- The bytes before the piece of a row that is not the first row with a piece. -/
  separator : List Value → List UInt8

/-- The layout of the value of a call, for the calls whose value is a text that shows the
arrangement of the rows:
- {lit}`group_concat` and {lit}`string_agg` ({name}`groupConcatValue`): the piece of a row is the
  text of the operand ({name}`concatText`), none for a NULL operand, after the separator of the row
  ({name}`concatSeparator`);
- {lit}`json_group_array` ({name}`Json.groupArray`): the piece of a row is the operand as JSON
  ({name}`Json.sqlValueText`), between {lit}`[` and {lit}`]`, after a comma;
- {lit}`json_group_object` ({name}`Json.groupObject`): the piece of a row is its member
  ({name}`Json.groupMembers`), none for a NULL label, between braces, after a comma.

A row whose JSON text the model cannot write has no piece here; the call then gives NULL, not a
text. The JSONB forms have the layout of the text forms. Each other call has no layout. -/
def Aggregate.textLayout (context : EvalContext) : Aggregate → Option TextLayout
  | .groupConcat operand separator => some
    { start := [], stop := []
      piece := fun row =>
        let value := operand.eval context row
        if value.isNull then none else some (concatText value)
      separator := fun row => concatSeparator (separator.map (·.eval context row)) }
  | .jsonGroupArray operand _ => some
    { start := [91], stop := [93]
      piece := fun row =>
        (Json.sqlValueText (operand.eval context row) (operand.givesJson context row)).toOption
      separator := fun _ => [44] }
  | .jsonGroupObject label value _ => some
    { start := [123], stop := [125]
      piece := fun row => match Json.groupMembers
          [(label.eval context row, value.eval context row, value.givesJson context row)] with
        | .ok [member] => some member
        | .ok _ | .error _ => none
      separator := fun _ => [44] }
  | .countRows | .count _ | .min .. | .max .. | .sum _ | .avg _ | .total _ => none

/-- The rows of {lit}`rows` that the layout can tell apart: of the rows with the same piece and the
same separator, the first only, in list order. Two such rows give the same bytes at each position,
so an arrangement needs to try only one of them at a position. -/
def TextLayout.distinctRows (layout : TextLayout) (rows : List (List Value)) :
    List (List Value) :=
  (rows.foldl (init := ([], [])) fun (kept, keys) row =>
    let key := (layout.piece row, layout.separator row)
    if keys.contains key then (kept, keys) else (row :: kept, key :: keys)).1.reverse

/-- An arrangement of {lit}`rows`, each of which has a piece, whose pieces give exactly the bytes
{lit}`text`: the piece of the first row, without a separator when {lit}`first` is true, then the
separator and the piece of each later row. The search tries the rows in list order, at each
position one row of each piece and separator ({name}`TextLayout.distinctRows`), and goes back when
the rest of the text does not match. It looks at most {lit}`fuel` rows deep. So rows with the
same piece and separator, also when their other columns differ, give one branch at a position, not
one branch for each row. The cost still can grow exponentially with the number of rows, for
example when pieces are prefixes of other pieces: the pieces {lit}`'a'` and {lit}`'aa'`, each on
many rows, with an empty separator, give many orders of the pairs to try. It gives
{lean}`(none : Option (List (List Value)))` when no arrangement gives the text. -/
def TextLayout.arrangeRows (layout : TextLayout) :
    Nat → Bool → List (List Value) → List UInt8 → Option (List (List Value))
  | _, _, [], text => if text.isEmpty then some [] else none
  | 0, _, _ :: _, _ => none
  | fuel + 1, first, rows@(_ :: _), text => (layout.distinctRows rows).findSome? fun row => do
    let piece ← layout.piece row
    let bytes := (if first then [] else layout.separator row) ++ piece
    if bytes.isPrefixOf text then
      (layout.arrangeRows fuel false (rows.erase row) (text.drop bytes.length)).map (row :: ·)
    else none

/-- The arrangement of the rows of a group that the text {lit}`bytes` of the call shows, for a
call with a layout ({name}`Aggregate.textLayout`): the rows with a piece in an order whose pieces
give the text between {lit}`start` and {lit}`stop` ({name}`TextLayout.arrangeRows`), then the rows
without a piece in their order. When several arrangements give the text, it gives the first that
the search finds. It gives {lean}`(none : Option (List (List Value)))` when the call has no
layout or no arrangement of the rows gives the text. -/
def Aggregate.decodeText (context : EvalContext) (call : Aggregate) (group : List (List Value))
    (bytes : List UInt8) : Option (List (List Value)) := do
  let layout ← call.textLayout context
  let body := bytes.drop layout.start.length
  if layout.start.isPrefixOf bytes && layout.stop.isSuffixOf body then
    let withPiece := group.filter (layout.piece · |>.isSome)
    let arranged ← layout.arrangeRows withPiece.length true withPiece
      (body.take (body.length - layout.stop.length))
    some (arranged ++ group.filter (layout.piece · |>.isNone))
  else none

/-- The arrangement of the rows of a group that the value {lit}`value` of the call shows
({name}`Aggregate.decodeText`).
- For a TEXT value, the decoder reads its bytes. It does this also for {lit}`jsonb_group_array`
  and {lit}`jsonb_group_object`: their value stays TEXT when the text does not parse as JSON
  ({name}`Json.textAsJsonb`).
- For a BLOB value of {lit}`jsonb_group_array` or {lit}`jsonb_group_object`, the decoder reads
  the JSONB tree ({name}`Json.readBlob`) and reads its minified JSON text
  ({name}`Json.renderNode`).

It gives
{lean}`(none : Option (List (List Value)))` for another value, for example NULL, for a BLOB of
another call or that is not JSONB of a tree, and when no arrangement of the rows gives the
text. A JSONB tree whose
minified text differs from the text of the call, for example a number in a JSON5 form, gives no
arrangement either.

For example, for {lit}`group_concat` over the rows {lit}`'a'` and {lit}`'b'`, the value
{lit}`'b,a'` gives the rows in reverse order. -/
def Aggregate.decodeArrangement (context : EvalContext) (call : Aggregate)
    (group : List (List Value)) : Value → Option (List (List Value))
  | .text bytes => call.decodeText context group bytes
  | .blob bytes => match call with
    | .jsonGroupArray _ true | .jsonGroupObject _ _ true => match Json.readBlob bytes with
      | .tree node => call.decodeText context group (Json.renderNode node)
      | .notJsonb | .undescribed => none
    | .jsonGroupArray _ false | .jsonGroupObject _ _ false | .groupConcat .. | .countRows
    | .count _ | .min .. | .max .. | .sum _ | .avg _ | .total _ => none
  | .null | .integer _ | .real _ => none

/-!
# Proposals for the choices of one group

The choices of a group of an aggregate query ({lit}`GroupCertificate`) that a finder of a block
proposes: the arrangements of the aggregate result columns that one result row shows
({lit}`Query.decodedColumns`), and for each reader, each row of the group, member of an extremum
class or arrangement of the rows ({lit}`Query.readerEdits`). These functions have no law: the
Level 1 check checks each certificate that they help to make.
-/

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

/-!
# Finders of the arrangements of the tie groups that the window cuts

The window of {lit}`OFFSET` and {lit}`LIMIT` takes a part of at most two tie groups of the sorted
records: the group in which the offset ends and the group in which the limit ends. The result
shows only which records of such a group the window takes, as a bag; the order of the other tie
groups is not visible. So the finders propose an arrangement only for these cut groups
({lit}`windowCuts`): each choice of the records that the window takes from each cut group, for
both cut groups together ({lit}`cutTieCandidates`), and the choice that the result rows show
({lit}`decodedCutTies`). These functions have no law: the Level 1 check checks each certificate
that they help to make.
-/

/-- For each group of {lit}`groups`, in order, the group with the number of its rows that the
window of {lit}`OFFSET` {lit}`skip` and {lit}`LIMIT` {lit}`keep` skips before it takes rows of
the group, and the number of rows that it takes, as {name}`Ranked.windowLists` cuts the groups. A
group is cut when the window takes some of its rows, but not all. For example, {lit}`OFFSET 1`
and {lit}`LIMIT 2` over groups of two rows give {lit}`(1, 1)`, {lit}`(0, 1)` and {lit}`(0, 0)`
for three groups. -/
def windowCuts {α : Type} : Nat → Option Nat → List (List α) → List (List α × Nat × Nat)
  | _, _, [] => []
  | skip, keep, group :: groups =>
    let before := min skip group.length
    let taken := match keep with
      | none => group.length - before
      | some count => min count (group.length - before)
    (group, before, taken) :: windowCuts (skip - before) (keep.map (· - taken)) groups

/-- The arrangement of the group {lit}`group` in which the window, which skips {lit}`before` rows
of the group, takes the rows {lit}`taken`, a sublist of the group: the other rows in their order,
with {lit}`taken` inserted after the first {lit}`before` of them. -/
def arrangeTaken {α : Type} [BEq α] (group taken : List α) (before : Nat) : List α :=
  let others := taken.foldl List.erase group
  others.take before ++ taken ++ others.drop before

/-- The entries of the tie arrangement to try for one group of {name}`windowCuts`: none, the
default order, then for a cut group the arrangement of each other choice of the rows that the
window takes ({name}`Proposals.sublistsOfLength`, without the choices that are equal to an
earlier one or have the rows that it takes in the default order). A group that the window does
not cut gets only none. The entries are lazy: each is made only when it is read. -/
def cutGroupEntries {α : Type} [BEq α] : List α × Nat × Nat → Proposals (Option (List α))
  | (group, before, taken) =>
    if 0 < taken && taken < group.length then
      let default := (group.drop before).take taken
      .cons none fun _ => ((((Proposals.sublistsOfLength taken group).eraseDupsFrom []).filter
        (!·.isPerm default)).map fun chosen => some (arrangeTaken group chosen before))
    else .ofList [none]

/-- The tie arrangements to try for the sorted tie groups {lit}`groups` under {lit}`OFFSET`
{lit}`skip` and {lit}`LIMIT` {lit}`keep`: each product of one entry of each cut group
({name}`cutGroupEntries`), both cut groups together. The first is {lean}`([] : List (List α))`,
the default order. The list is lazy: a search that reads only the first arrangements does not
make the others. The number is the product of the numbers of the choices of the rows that the
window takes from each cut group: for each cut group at most the binomial coefficient of its rows
and the rows that the window takes. Equal rows can make it less: choices that are the same list,
and choices that are a permutation of the default choice, count once. Two other choices with
the same rows in another order count twice. A group that the window does not cut adds no
choice. -/
def cutTieCandidates {α : Type} [BEq α] (skip : Nat) (keep : Option Nat) (groups : List (List α)) :
    Proposals (List (List α)) :=
  (Proposals.cartesian ((windowCuts skip keep groups).map cutGroupEntries)).map (·.filterMap id)

/-- The tie arrangement that the result rows {lit}`shown` give for the sorted tie groups
{lit}`groups` under {lit}`OFFSET` {lit}`skip` and {lit}`LIMIT` {lit}`keep`, with the result row
{lit}`row r` of each record {lit}`r`. It removes from {lit}`shown` the result rows of the groups
that the window takes fully, then takes for each cut group, in order, its first records whose
result rows are in the rest of {lit}`shown`, each time without that row. It gives one entry for
each cut group whose taken records differ from the default, and
{lean}`(none : Option (List (List α)))` when a cut group gets too few records. Its cost grows
with the number of records times the number of result rows. When a result row can come from both
cut groups, it can take the row for the wrong group; the candidates
({name}`cutTieCandidates`) cover that case. -/
def decodedCutTies {α β : Type} [BEq α] [BEq β] (row : α → β) (skip : Nat) (keep : Option Nat)
    (groups : List (List α)) (shown : List β) : Option (List (List α)) := do
  let cuts := windowCuts skip keep groups
  let rest := (cuts.filter fun (group, _, taken) => taken == group.length).foldl
    (fun rest (group, _, _) => group.foldl (fun rest record => rest.erase (row record)) rest) shown
  let picks := cuts.filter fun (group, _, taken) => 0 < taken && taken < group.length
  let (_, entries) ← picks.foldlM (init := (rest, [])) fun (rest, entries) (group, before, taken) =>
    let (rest, chosen) := group.foldl (init := (rest, [])) fun (rest, chosen) record =>
      if chosen.length < taken && rest.contains (row record) then
        (rest.erase (row record), chosen ++ [record])
      else (rest, chosen)
    if chosen.length < taken then none
    else if chosen.isPerm ((group.drop before).take taken) then some (rest, entries)
    else some (rest, entries ++ [arrangeTaken group chosen before])
  some entries

/-! Proposals for one block of a query. The finder tries the choices visible in the target
before it enumerates other choices. The check validates each proposal against the block. -/

/-- The groups of the run of a query over source rows that a certificate can name: the groups of
the rows that {lit}`WHERE` keeps ({name}`queryGroups`), for an aggregate query that is not
compound; none for another query. -/
def Query.runGroups (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (List (List Value)) :=
  if query.aggregate && query.compound.isNone then
    queryGroups context query (filtered context query rows)
  else []

/-- The tie groups of the sorted records of a query under a certificate
({name}`Query.uniqueRecords` in the stable order of {name}`Query.recordOrder`), as the evaluator
cuts them ({name}`Ranked.rankLists`). -/
def Query.sortedTieGroups (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) : List (List Record) :=
  Ranked.rankLists query.recordOrder (query.uniqueRecords context rows certificate)

/-- The {lit}`OFFSET` and the {lit}`LIMIT` of the run of a query: those of the query with its window
bound to the values of the context ({name}`Query.bindWindow`), as the run binds them. When
{name}`Query.bindWindow` cannot convert a value that it reads to an integer, the result is the
literal window of the query. -/
def Query.boundWindow (context : EvalContext) (query : Query) : Nat × Option Nat :=
  match query.bindWindow context.parameters with
  | some bound => (bound.offset, bound.limit)
  | none => (query.offset, query.limit)

/-- The tie arrangements that the result rows {lit}`shown` give for the query under a certificate
({name}`decodedCutTies` over {name}`Query.sortedTieGroups`, with the bound window
{name}`Query.boundWindow`), as a list with at most one entry: none when they give no arrangement
or the default one. -/
def Query.decodedTies (context : EvalContext) (query : Query) (rows : List (List Value))
    (shown : List (List Value)) (certificate : BlockCertificate) : List (List (List Record)) :=
  let (skip, keep) := query.boundWindow context
  ((decodedCutTies Prod.fst skip keep (query.sortedTieGroups context rows certificate)
    shown).filter (!·.isEmpty)).toList

/-- Arrangements that keep one member of each equivalence class of {lit}`same`.
Choose one distinct value per class. If any member passes {lit}`preferred`, choose only
among those members. To try every member, use a predicate that is always false, for example
{lean}`fun (_ : Nat) => false` for natural numbers. For any input, choosing the first member
of each class gives {lit}`none`.
Each other choice moves one copy of each representative to the front of the input. -/
def representativeOrders {α : Type} [BEq α] (same : α → α → Bool) (preferred : α → Bool)
    (input : List α) : Proposals (Option (List α)) :=
  let heads := Bag.firstOfEach same input
  let choices := heads.map fun head =>
    let members := (input.filter (same head)).eraseDups
    let visible := members.filter preferred
    Proposals.ofList (if visible.isEmpty then members else visible)
  (Proposals.cartesian choices).map fun picked =>
    if picked == heads then none else some (picked ++ picked.foldl List.erase input)

/-- The certificates to try over {lit}`certificate`, with each arrangement before {lit}`DISTINCT`
and each arrangement of the tie groups that the window cuts:
- the arrangement before {lit}`DISTINCT`, for a {lit}`SELECT DISTINCT` that is not compound:
  one member of each class ({name}`representativeOrders`). If the class contains a member
  whose output row occurs in the result rows {lit}`shown`, choose only among such members.
  When {lit}`shown` is {lit}`none`, the first proposal is the default and does not construct
  the classes;
- the tie arrangements: with the result rows {lit}`shown`, first the arrangement that they give
  ({name}`Query.decodedTies`); then each choice of the records that the window takes from each
  tie group that it cuts ({name}`cutTieCandidates` over {name}`Query.sortedTieGroups`), the default
  order first. The window is the bound window ({name}`Query.boundWindow`). The choices are lazy:
  the decoded arrangement comes before any choice is made.
Use {lean}`(none : Option (List (List Value)))` for {lit}`shown` without a result. -/
def Query.orderCandidates (context : EvalContext) (query : Query) (rows : List (List Value))
    (shown : Option (List (List Value))) (certificate : BlockCertificate) :
    Proposals BlockCertificate :=
  let found := records context query (filtered context query rows) certificate
  let distincts : Proposals (Option (List Record)) :=
    match query.distinct, query.compound with
    | some collations, none =>
      let orders := fun preferred => representativeOrders (sameRecord collations) preferred found
      match shown with
      | none => .cons none fun _ => (orders (fun _ => false)).drop1
      | some target => orders fun record => target.contains record.1
    | _, _ => .ofList [none]
  distincts.flatMap fun distinct =>
    let arranged := { certificate with distinct }
    let decoded := (shown.map (query.decodedTies context rows · arranged)).getD []
    let (skip, keep) := query.boundWindow context
    ((Proposals.ofList decoded).append fun _ =>
      cutTieCandidates skip keep (query.sortedTieGroups context rows arranged)).map
      fun ties => { arranged with ties }

/-- The certificates to try over source rows, with the proposals {lit}`decoded` of the column
choices of each group and the result rows {lit}`shown`: each product of one choice of each group
({name}`Query.groupCandidates`, with {lean}`[[]]` for a group without proposals), each with the
arrangements of {name}`Query.orderCandidates`. The first is the first proposal of each group with
no other choice of a group, and with the tie arrangement that {lit}`shown` gives
({name}`Query.decodedTies`), or the default tie order when it gives none. -/
def Query.blockCandidates (context : EvalContext) (query : Query) (rows : List (List Value))
    (decoded : List (List Value) → List (List (Nat × CallChoice)))
    (shown : Option (List (List Value))) : Proposals BlockCertificate :=
  let groups := query.runGroups context rows
  (Proposals.cartesian (groups.map fun group => query.groupCandidates context group
    (if (decoded group).isEmpty then [[]] else decoded group))).flatMap
    fun choices => query.orderCandidates context rows shown { groups := groups.zip choices }

/-- Rows of visible result cells for the block decoders. Each absent cell marks a hidden
column. Use {lean}`([] : List (List (Option Value)))` to enumerate without a hint. -/
abbrev FinderHint := List (List (Option Value))

/-- Read all the cells of a ranked target in sample order. A single output row gives one
hint row with a value at each column. -/
def FinderHint.ofResult (result : Ranked (List Value)) : FinderHint :=
  (result.flatMap (·.sample rowOrder)).map (·.map some)

/-- Try the choices visible in the supplied cells before enumeration. For example, a caller
can supply one known aggregate value. Only complete rows guide DISTINCT and cut ties.
Use an empty hint for enumeration alone. -/
def Query.proposalsWithHint (context : EvalContext) (query : Query) (rows : List (List Value))
    (hint : FinderHint) : Proposals BlockCertificate :=
  let proposals :=
    let shown := hint.filterMap (·.mapM id)
    let decoded := fun group => query.decodedColumns context group hint
    let needsRepresentative := query.distinct.isSome && query.compound.isNone &&
      (let kept := query.uniqueRecords context rows
       shown.any fun row => !kept.any (·.1 == row))
    if !hint.isEmpty && (needsRepresentative ||
        (query.runGroups context rows).any (fun group => !(decoded group).isEmpty) ||
        !(query.decodedTies context rows shown {}).isEmpty) then
      query.blockCandidates context rows decoded (some shown)
    else .nil
  proposals.append fun _ => query.blockCandidates context rows (fun _ => []) none

/-- Propose certificates over source rows with all target cells visible. For a partial
target, supply its visible cells to {name}`Query.proposalsWithHint`. -/
def Query.proposalsOn (context : EvalContext) (query : Query) (rows : List (List Value))
    (result : Ranked (List Value)) : Proposals BlockCertificate :=
  query.proposalsWithHint context rows (.ofResult result)

/-- Search for a certificate over source rows. Try at most {lit}`limit` proposals from
{name}`Query.proposalsOn`. For example, a budget of one checks only the first proposal. -/
def Query.findOn (context : EvalContext) (query : Query) (rows : List (List Value))
    (result : Ranked (List Value)) (limit : Nat) : SearchOutcome BlockCertificate :=
  (query.proposalsOn context rows result).search (fun c => query.checkOn context rows c result)
    limit

/-- Search over the rows of a database block. Each proposal must pass the check over the
source rows, and the source itself must be faultless. If the source is missing or faulty,
even the default proposal fails. Use an empty initial database option for a single state. -/
def Query.findCertificate (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (result : Ranked (List Value)) (limit : Nat) :
    SearchOutcome BlockCertificate :=
  match query.source context database initial with
  | some src =>
    (query.proposalsOn context src.rows result).search
      (fun c => src.fault == .none && query.checkOn context src.rows c result) limit
  | none => (Proposals.ofList [({} : BlockCertificate)]).search (fun _ => false) limit

end Belay.Sqlite.Model.Resolved
