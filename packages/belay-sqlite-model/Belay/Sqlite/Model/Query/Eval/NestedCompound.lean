module

import Belay.Sqlite.Model.Bags.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Eval.CompoundRows
import Belay.Sqlite.Model.Query.Eval.CompoundRun
import Belay.Sqlite.Model.Query.Eval.PossibleResults
import Belay.Sqlite.Model.Query.Eval.QueryResults
import Belay.Sqlite.Model.Query.Eval.QueryWindow
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Run a compound over its operand occurrences. Each occurrence supplies its own ordered
rows and ending, including when several occurrences expand the same resolved index. -/

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- The windowed tie groups in their chosen order and the ending for one query occurrence.
Flatten the groups for a parent that consumes the rows. -/
structure NestedResult where
  /-- Each list is one tie group after the window, in the chosen row order. -/
  groups : List (List (List Value)) := []
  /-- The end of the run. Use {lean}`RunEnd.done` for success. -/
  ending : RunEnd := .done
  /-- Whether all inputs required to justify the ranking were available. An ending can skip a
  compound operand whose window did not bind. Such a run can finish without a ranking witness. -/
  hasRanking : Bool := true
  /-- Whether the local choices and the choices at the child occurrences are valid. -/
  valid : Bool := true

/-- The windowed groups over selected records. For a stable sample use an empty certificate. -/
def Query.windowGroups (q : Query) (records : List Record) (c : BlockCertificate) :
    List (List (List Value)) :=
  (Ranked.windowLists q.offset q.limit (Ranked.arrangeGroups c.ties
    (Ranked.rankLists q.recordOrder records))).map (·.map Prod.fst)

/-- Number the operands from the given position in written order. The operator sequence
determines the type of the choices on the numbered terms. -/
def numberTerms : (ops : List CompoundOperator) → Nat →
    { terms : List (CompoundOperator × Nat) // compoundOperators terms = ops }
  | [], _ => ⟨[], rfl⟩
  | op :: ops, i =>
    let rest := numberTerms ops (i + 1)
    ⟨(op, i) :: rest.val, congrArg (op :: ·) rest.property⟩

/-- Read the choice at a zero-based operator position. Use the default for an absent position
or a different operator. The caller supplies the operator from the same numbered terms. -/
def CompoundChoices.atPosition : (ops : List CompoundOperator) → CompoundChoices ops →
    Nat → (op : CompoundOperator) → OperatorChoice op
  | [], _, _, op => OperatorChoice.sample op
  | head :: _, c, 0, op => if h : head = op then h ▸ c.1 else OperatorChoice.sample op
  | _ :: tail, c, i + 1, op => atPosition tail c.2 i op

/-- Test the expression lookups on one row for a softened input. Arithmetic and JSON
failures of the expression itself do not affect this test. -/
def Expr.readsSoftened (ctx : EvalContext) (row : List Value) (e : Expr) : Bool :=
  e.any fun
    | .exists i | .subquery i | .inQuery _ i .. => (ctx.subqueries i row).fault != .none
    | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull ..
    | .arithmetic .. | .cast .. | .coalesce .. | .json .. | .now _ | .date .. | .scalar ..
    | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false

/-- Run a compound with one child per operand. An absent operand has an uncertain ending.
A short circuit can skip it. Each operator checks its choice against the selected rows of
its operands. The window and the ending read the same choices. Use the sample choices to
retain the input representatives. In a table context, check the expression sort keys
on the enclosing row when at least one combined record uses them. -/
def Compound.runOccurrences (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (Option NestedResult)) (block : BlockCertificate)
    (choices : CompoundChoices (compoundOperators cmp.rest)) (tableReads : Bool := false) :
    Option NestedResult :=
  if children.length != cmp.rest.length + 1 then none else do
    let runs := children.map (·.getD { ending := .may })
    let ops := compoundOperators cmp.rest
    let numbered := numberTerms ops 1
    let localCmp := { cmp with first := 0, rest := numbered.val }
    let read := fun (i : Nat) => (runs[i]?.map (·.groups.flatten)).getD []
    let localCtx := { ctx with subqueries := fun i _ =>
      { rows := read i, fault := .none, ending := (runs[i]?.map (·.ending)).getD .may } }
    let (rows, valid) := combinedRows cmp.collations read CompoundOperator.validChoice
      numbered.val (numbered.property.symm ▸ choices) (read 0, true)
    let records := rows.map (q.compoundRecord ctx outer)
    let groups := Ranked.rankLists q.recordOrder records
    let localValid := block.groups.isEmpty && block.distinct.isNone &&
      block.ties.all fun arranged => groups.any (arranged.isPerm ·)
    let ending := localCmp.ending localCtx q outer fun i =>
      CompoundChoices.atPosition ops choices (i - 1)
    let inputs := (q.bindWindow ctx.parameters).isSome && children.all (·.any (·.hasRanking))
    return {
      groups := ((q.bindWindow ctx.parameters).map (·.windowGroups records block)).getD []
      ending
      hasRanking := if tableReads then
        inputs && (rows.isEmpty ||
          !q.orderBy.any fun t => t.key.expressions.any (·.readsSoftened ctx outer))
        else inputs
      valid := runs.all (·.valid) && valid && localValid }

end Belay.Sqlite.Model.Resolved
