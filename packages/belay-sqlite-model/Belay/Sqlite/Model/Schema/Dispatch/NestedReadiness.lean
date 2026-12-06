import Belay.Sqlite.Model.Queries.Evaluation.NestedCheck
import Belay.Sqlite.Model.Schema.Dispatch.QueryReadiness

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- Whether a block can read arbitrary rows without a function fault or sum overflow.
A projection or concatenation of columns passes on every input. -/
def Query.safeOnAnyRows (q : Query) : Bool :=
  q.sumFree && q.expressions.all (fun e => !e.any Expr.isFallibleCall && !e.any Expr.namesSubquery)

/-- Determine the ending of a block on fixed source rows. An unresolved lookup or a
choice-dependent overflow gives the uncertain ending. -/
def Query.leafEnding (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (seed : SourceRows) : RunEnd :=
  match q.joinOccurrences ctx db initial q.sources [] seed with
  | some (.ok src) =>
    let run := q.run ctx src.rows
    if q.readinessWith ctx src run == .refused then .may else run.blockEnding q src
  | none => .may
  | some (.error _) => .may

/-- The ending of a parent with a bound window over one derived source.
A child that succeeds supplies rows to a block that can read any rows. A failed
child contributes only the ending that the demand rule forwards. -/
def Query.singleSourceEnding (ctx : EvalContext) (q child : Query) (ending : RunEnd) :
    Option RunEnd :=
  if ending == .done then do
    let bound ← q.bindWindow ctx.parameters
    if bound.safeOnAnyRows then some .done else none
  else some (q.derivedEnding child ending)

/-- Test the error of a two-term compound before its right term supplies rows.
An ordered compound or direct chain binds its window first. An unordered set operation
reads its left term into a temporary table first. No answer leaves the other demand
rules to decide. -/
def _root_.Belay.Sqlite.Model.CompoundOperator.leftError (q : Query) (ctx : EvalContext)
    (op : CompoundOperator) (left : RunEnd) :
    Option RunEnd :=
  let bound := q.bindWindow ctx.parameters
  if !q.orderBy.isEmpty then if bound.isNone then some .mismatch else none
  else match op with
  | .unionAll =>
    match bound with
    | none => some .mismatch
    | some b =>
      let end_ := left.direct {offset := b.offset, limit := b.limit}
      if b.limit != some 0 && end_ != .done then some end_ else none
  | _ => if left.intoTable != .done then some left.intoTable else none

/-- If the left operand has a definite ending, try the window and left operand of a
two-term compound first. No answer leaves the remaining operands to the ordinary test. -/
def Compound.twoTermError (ctx : EvalContext) (q : Query) (cmp : Compound)
    (operands : List (Option RunEnd)) : Option RunEnd := do
  let [(op, _)] := cmp.rest | none
  let [some le, _] := operands | none
  guard (le != .may)
  op.leftError q ctx le

/-- A missing operand or incorrect operand count leaves the compound uncovered.
All successful operands and a bound window give success. In the remaining cases, a
derived source in an operand ({lit}`nested`) or an uncertain operand gives refusal.
Other cases use the existing compound evaluator. -/
def Compound.readEndings (ctx : EvalContext) (q : Query) (cmp : Compound)
    (nested : Bool) (operands : List (Option RunEnd)) : Option RunEnd :=
  if let some e := cmp.twoTermError ctx q operands then some e
  else if operands.length != cmp.rest.length + 1 || operands.any (·.isNone) then none
  else if (q.bindWindow ctx.parameters).isSome && operands.all (· == some .done) then some .done
  else if nested || operands.contains (some .may) then some .may else none

/-- Determine the ending of each sibling. No answer leaves the occurrence on the existing
evaluator. The uncertain ending refuses the query. A definite ending describes every
valid run. Use no enclosing row at the root. -/
def Occurrences.endings (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → List (Option RunEnd)
  | .nil, _ => []
  | .cons q cs ss, outer =>
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let seed : SourceRows :=
      { rows := [cells], width := cells.length, outer := cells, fault := .none }
    let children := fun _ : Unit => cs.endings ctx db initial (some cells)
    let head := match q.compound with
      | some cmp => cmp.readEndings ctx q (cs.queries.any (fun child =>
          child.sources.any (·.source.isSubquery))) (children ())
      | none =>
        if q.skipsDerived ctx then some .done
        else if (q.bindWindow ctx.parameters).isNone && q.directProjection then some .mismatch
        else match cs with
          | .nil => some (q.leafEnding ctx db initial seed)
          | .cons child _ .nil => do
            let [⟨_, .subquery .., _⟩] := q.sources | none
            let ending ← (children ()).head?.join
            q.singleSourceEnding ctx child ending
          | _ => none
    head :: ss.endings ctx db initial outer

/-- The readiness of a linked query. A missing answer preserves existing dispatch.
The uncertain ending refuses the query. A successful answer supplies a ranking, and
any other definite ending gives its error. Use no initial database for a single state. -/
def LinkedRoot.readiness {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) : Option RunEnd := do
  let sample ← root.run ctx db initial root.tree.sample
  if sample.ending == .done && !sample.hasRanking then none
  else (root.tree.endings ctx db initial none).head?.join

end Belay.Sqlite.Model.Resolved
