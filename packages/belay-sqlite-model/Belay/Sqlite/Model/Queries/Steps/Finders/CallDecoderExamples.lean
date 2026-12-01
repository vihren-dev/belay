import Belay.Sqlite.Model.Queries.Steps.Finders.CallDecoders
import Belay.Sqlite.Model.Queries.Steps.BlockCheckExamples

set_option doc.verso true

/-!
# Examples of the decoders of the text aggregates over rows that differ in other columns

The decoder of {lit}`group_concat(c1)` reads rows whose operands are equal and whose other column
{lit}`c0` differs. Such rows give the same piece and the same separator, so the decoder tries one
of them at each position ({lit}`TextLayout.distinctRows`):

- The kernel decodes {lit}`'a,a'` over two such rows and gives the rows in their order.
- The compiled decoder rejects a text that twelve such rows cannot give, and ends fast. A search
  that tried each order of the twelve rows would try about 479 million orders.
-/

namespace Belay.Sqlite.Model.CallDecoderExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved BlockCheckExamples

/-- {lit}`group_concat(c1)`. -/
def concatSecond : Aggregate := .groupConcat (.column 1) none

/-- The rows {lit}`(1, 'a')`, ..., {lit}`(count, 'a')`: equal operands, other keys. -/
def sameOperand (count : Nat) : List (List Value) :=
  (List.range count).map fun index => [.integer (index + 1 : Nat), text "a"]

-- Two rows with the operand `'a'` give `'a,a'` in their order.
example : concatSecond.decodeArrangement context (sameOperand 2) (text "a,a") =
    some (sameOperand 2) := by decide +kernel

-- Twelve rows with the operand `'a'` cannot give eleven pieces `'a'` and then `'b'`; the decoder
-- tries one row at each position and says so fast.
#guard concatSecond.decodeArrangement context (sameOperand 12)
    (text (String.intercalate "," (List.replicate 11 "a" ++ ["b"]))) == none

end Belay.Sqlite.Model.CallDecoderExamples
