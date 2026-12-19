module

import Belay.Sqlite.Model.Query.Calm.SingleRanking
import Belay.Sqlite.Model.Query.Eval.CompoundChoices
import Belay.Sqlite.Model.Query.Eval.CompoundRun
import Belay.Sqlite.Model.Query.Eval.NestedCompound
import Belay.Sqlite.Model.Query.Eval.NestedRun
import Belay.Sqlite.Model.Query.Eval.QueryFunctions
import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Test the availability of the input rows and the window of a flat block. Success
of this test supplies a ranking even when the block has a definite error. -/
def Query.flatInputs (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (outer : Option (List Value)) : Bool :=
  let cells := outer.elim [] fun row =>
    row.take q.outer ++ List.replicate (q.outer - row.length) .null
  let seed : SourceRows :=
    { rows := [cells], width := cells.length, outer := cells, fault := .none }
  q.compound.isNone && (q.bindWindow ctx.parameters).isSome &&
    (q.joinOccurrences ctx db initial q.sources [] seed).any (·.isOk)

/-- Check each operand for a ranking on valid choices. A successful child summary
supplies a ranking even for a nested operand. A flat block can also supply one on error.
Use the endings in written order. -/
def Occurrences.knownRanks (ctx : EvalContext) (db : Database) (initial : Option Database)
    (outer : Option (List Value)) : Occurrences → List (Option RunEnd) → Bool
  | .nil, [] => true
  | .cons q cs ss, e :: tail =>
    let flat := match cs with | .nil => q.flatInputs ctx db initial outer | .cons .. => false
    (e == some .done || flat) && ss.knownRanks ctx db initial outer tail
  | _, _ => false

/-- The selected list of rows of the first sibling when its listing succeeds. -/
def Occurrences.firstRows (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → Option (List (List Value))
  | .nil, _ => none
  | .cons q cs _, outer => do
    let [r] ← (Occurrences.cons q cs .nil).onlyRankings ctx db initial outer | none
    return r.toBag.sample rowOrder

/-- The ending of a two-term compound on the supplied left rows and operand endings.
The window and the operator determine when a count or an ending is read. Use the same
SQLite demand calculation as the full compound run. -/
def _root_.Belay.Sqlite.Model.CompoundOperator.twoEnd (ctx : EvalContext) (q : Query)
    (op : CompoundOperator)
    (left : List (List Value)) (le re : RunEnd) : RunEnd :=
  let cmp : Compound := { first := 0, rest := [(op,1)], collations := [] }
  let read := fun (i : Nat) (_ : List Value) =>
    { rows := if i == 0 then left else [], ending := if i == 0 then le else re,
      fault := .none : SubqueryRun }
  cmp.ending { ctx with subqueries := read } q []

/-- A refused child can have any ending. A definite child has only its reported ending.
These six alternatives describe endings only. They do not enumerate certificates. -/
def RunEnd.alternatives (ending : RunEnd) : List RunEnd :=
  if ending == .may then [.done, .may, .function, .overflow false, .overflow true, .mismatch]
  else [ending]

/-- Decide the ending for two operands when both rankings are available. Supply the left row count
except for UNION. For a refused operand, check that every possible ending gives
the same compound ending. This includes a right operand skipped by a full direct window. -/
def Compound.pairEnding (q : Query) (ctx : EvalContext) (cmp : Compound)
    (operands : List (Option RunEnd)) (left : Option (List (List Value))) : Option RunEnd := do
  let [(op, _)] := cmp.rest | none
  let [some le, some re] := operands | none
  let input := if op == .union then some [] else left
  let rows ← input
  let run := CompoundOperator.twoEnd ctx q op rows
  let answer := run le re
  if le.alternatives.all (fun l => re.alternatives.all (fun r => run l r == answer))
    then some answer else some .may

end Belay.Sqlite.Model.Resolved
