module

import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep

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

end Belay.Sqlite.Model.Resolved
