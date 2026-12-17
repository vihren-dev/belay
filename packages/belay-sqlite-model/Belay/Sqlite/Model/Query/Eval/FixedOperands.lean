module

import Belay.Sqlite.Model.Query.Calm.DirectReadiness
import Belay.Sqlite.Model.Query.Calm.OperandReadiness
import Belay.Sqlite.Model.Query.Eval.CompoundChoices
import Belay.Sqlite.Model.Query.Eval.CompoundRows
import Belay.Sqlite.Model.Query.Eval.CompoundRun
import Belay.Sqlite.Model.Query.Eval.NestedCompound
import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Test the bag of every prefix. A missing right input is safe only when EXCEPT or
INTERSECT skips it because the accumulated left bag is empty. -/
def fixedPrefixes (cols : List Collation) (read : Nat → Option (List (List Value))) :
    List (CompoundOperator × Nat) → List (List Value) → Bool
  | [], _ => true
  | (op,i) :: rest, left =>
    let right := (read i).getD []
    let fixed := if (read i).isSome then op.keepsCertain cols left right
      else (op == .except || op == .intersect) && left.isEmpty
    fixed && fixedPrefixes cols read rest (op.combine cols left right)

/-- Use the existing compound demand calculation on definite operand summaries and fixed
prefix bags. An unlisted right operand can be skipped by an empty EXCEPT or INTERSECT.
Use no outer cells for a root query. -/
def Compound.fixedEnding (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (ends : List (Option RunEnd)) (input : Nat → Option (List (List Value))) :
    Option RunEnd := do
  guard (ends.length == cmp.rest.length + 1)
  let steps := (numberTerms (compoundOperators cmp.rest) 1).val
  let first ← input 0
  guard (fixedPrefixes cmp.collations input steps first)
  let reference := {ctx with subqueries := fun i _ =>
    {rows := (input i).getD [], fault := .none,
      ending := if (input i).isSome then (ends[i]?.join).getD .may else .may}}
  return ({cmp with first := 0, rest := steps} : Compound).ending reference q outer

/-- Select the first available demand rule for a compound with ranked operands.
A direct chain uses row counts, a final materialization can use the left count alone,
and a longer materialization uses fixed prefix bags. An unbound window can report an error. -/
def Compound.operandEnding (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (ends : List (Option RunEnd)) (input : Nat → Option (List (List Value))) :
    Option RunEnd :=
  if (q.bindWindow ctx.parameters).isSome then
    (cmp.directEnding ctx q ends (fun i => (input i).map List.length)).orElse fun _ =>
      (cmp.pairEnding q ctx ends (input 0)).orElse fun _ => cmp.fixedEnding ctx q outer ends input
  else (cmp.fixedEnding ctx q outer ends input).filter (· != .done)

end Belay.Sqlite.Model.Resolved
