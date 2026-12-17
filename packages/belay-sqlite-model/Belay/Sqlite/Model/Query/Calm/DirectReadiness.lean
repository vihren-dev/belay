module

import Belay.Sqlite.Model.Query.Calm.OperandReadiness
import Belay.Sqlite.Model.Query.Eval.CompoundChoices
import Belay.Sqlite.Model.Query.Eval.NestedCompound
import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.CompoundRun
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- Determine direct-chain demand in written order. A full window skips all later
operands. A successful operand needs its size only when another operand follows. -/
def directSummary (read : Nat → Option RunEnd × Option Nat) (count : WindowCount) :
    List Nat → Option RunEnd
  | [] => some .done
  | i :: tail =>
    if count.limit == some 0 then some .done else do
      let e ← (read i).1
      match e.direct count with
      | .done =>
        if tail.isEmpty then some .done else do
          let n ← (read i).2
          directSummary read (count.after n) tail
      | .mismatch => some .mismatch
      | .function => some .function
      | .overflow grouped => some (.overflow grouped)
      | .may => some .may

/-- If all operators are UNION ALL, a bound window counts the operands in written
order. Unknown row counts are needed only at reached successful nonfinal operands. -/
def Compound.directEnding (ctx : EvalContext) (q : Query) (cmp : Compound)
    (ends : List (Option RunEnd)) (sizes : Nat → Option Nat) : Option RunEnd := do
  let bound ← q.bindWindow ctx.parameters
  let steps := (numberTerms (compoundOperators cmp.rest) 1).val
  guard ((q.orderBy.isEmpty && steps.all (fun step => step.1 == .unionAll)) &&
    ends.length == cmp.rest.length + 1)
  directSummary (fun i => ((ends[i]?).join, sizes i))
    {offset := bound.offset, limit := bound.limit} (0 :: steps.map Prod.snd)

/-- Return the fixed rows at one sibling index. An absent index or uncertain bag gives no rows. -/
def Occurrences.rowsAt (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → Nat → Option (List (List Value))
  | .nil, _, _ => none
  | t@(.cons _ _ _), outer, 0 => t.firstRows ctx db initial outer
  | .cons _ _ ss, outer, i + 1 => ss.rowsAt ctx db initial outer i

end Belay.Sqlite.Model.Resolved
