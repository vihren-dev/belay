import Belay.Sqlite.Model.Queries.Evaluation.SingleRanking

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Test whether each sibling is a block with available input rows and a bound window.
Each valid selection of these inputs supplies the ranking needed by a compound. -/
def Occurrences.flatRanked (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → Bool
  | .nil, _ => true
  | .cons q .nil ss, outer =>
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let seed : SourceRows :=
      { rows := [cells], width := cells.length, outer := cells, fault := .none }
    q.compound.isNone && (q.bindWindow ctx.parameters).isSome &&
      (q.joinOccurrences ctx db initial q.sources [] seed).any (·.isOk) &&
      ss.flatRanked ctx db initial outer
  | .cons _ (.cons ..) _, _ => false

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

/-- Decide the ending for two operands when the first row count is fixed and both
rankings are available. For a refused operand, check that every possible ending gives
the same compound ending. This includes a right operand skipped by a full direct window. -/
def Compound.pairEnding (q : Query) (ctx : EvalContext) (cmp : Compound)
    (operands : List (Option RunEnd)) (left : Option (List (List Value))) : Option RunEnd := do
  let [(op, _)] := cmp.rest | none
  let [some le, some re] := operands | none
  let rows ← left
  let run := CompoundOperator.twoEnd ctx q op rows
  let answer := run le re
  if le.alternatives.all (fun l => re.alternatives.all (fun r => run l r == answer))
    then some answer else some .may

end Belay.Sqlite.Model.Resolved
