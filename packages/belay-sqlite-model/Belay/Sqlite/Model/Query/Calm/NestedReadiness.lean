module

import Belay.Sqlite.Model.Bags.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Calm.DirectReadiness
import Belay.Sqlite.Model.Query.Calm.OperandReadiness
import Belay.Sqlite.Model.Query.Calm.QueryReadiness
import Belay.Sqlite.Model.Query.Calm.SingleRanking
import Belay.Sqlite.Model.Query.Eval.BlockCertificate
import Belay.Sqlite.Model.Query.Eval.CompoundRun
import Belay.Sqlite.Model.Query.Eval.FixedOperands
import Belay.Sqlite.Model.Query.Eval.NestedCompound
import Belay.Sqlite.Model.Query.Eval.NestedRun
import Belay.Sqlite.Model.Query.Eval.QueryJoins
import Belay.Sqlite.Model.Query.Eval.QueryRun
import Belay.Sqlite.Model.Query.Eval.QueryWindow
import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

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

/-- The linked ending of a block from its readiness on source rows.
For example, a sum that overflows in some orders gives {name}`RunEnd.may`. -/
def Query.checkedBlockEnding (ctx : EvalContext) (q : Query) (src : SourceRows) : RunEnd :=
  match q.readinessOn ctx src with
  | .noneFails => .done
  | .fails .integerOverflow => .overflow !q.groupBy.isEmpty
  | .fails .datatypeMismatch => .mismatch
  | .fails .functionError => .function
  | .fails .unmodeled | .fails (.prepare _) | .fails .transactionAlreadyActive
  | .fails .noActiveTransaction | .fails .constraintViolation | .fails .constraintFail
  | .fails .constraintRollback | .fails .nullColumnDefault
  | .fails .nonConstantColumnDefault | .fails .checkColumnDefault
  | .fails .referenceColumnDefault | .refused => .may

/-- The source rows after joining a derived result to the seed. Use the rows of a
child ranking to test readiness when each child run gives the same bag. -/
def QuerySource.derivedRows (ctx : EvalContext) (j : QuerySource) (width : Nat)
    (seed : SourceRows) (rows : List (List Value)) : SourceRows :=
  { seed with rows := joinRows ctx seed.width seed.rows j width rows seed.outer
              width := seed.width + width }

/-- When a fallible parent cannot use the arbitrary-row rule, check the selected input
before falling back to existing dispatch. Use this check only when each child has a fixed ranking.
Refuse if the block cannot establish its ending on those rows. -/
def Query.uncertainSource (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (cs : Occurrences) (cells : List Value) (seed : SourceRows) : Bool :=
  (cs.onlyRankings ctx db initial (some cells)).isSome &&
    let uses := cs.queries.zip (cs.run ctx db initial cs.sample (some cells))
    match q.joinOccurrences ctx db initial q.sources uses seed with
    | some (.ok src) => q.readinessOn ctx src == .refused
    | none | some (.error _) => true

/-- Classify a join outside the single-source rule. A child with an uncertain ending,
or a fallible parent with fixed inputs and an uncertain ending, needs refusal. Other joins
can use the previous evaluator. Use the same seed and summaries as the occurrence run. -/
def Query.uncoveredJoin (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (cs : Occurrences) (cells : List Value) (seed : SourceRows)
    (children : List (Option RunEnd)) : Option RunEnd :=
  if children.contains (some .may) ||
      (!q.safeOnAnyRows && q.uncertainSource ctx db initial cs cells seed) then some .may else none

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
  | .union | .intersect | .except => if left.intoTable != .done then some left.intoTable else none

/-- If the left operand has a definite ending, try the window and left operand of a
two-term compound first. No answer leaves the remaining operands to the ordinary test. -/
def Compound.twoTermError (ctx : EvalContext) (q : Query) (cmp : Compound)
    (operands : List (Option RunEnd)) : Option RunEnd := do
  let [(op, _)] := cmp.rest | none
  let [some le, _] := operands | none
  guard (le != .may)
  op.leftError q ctx le

/-- First try the two-term left error, even if the right summary is missing.
Otherwise a missing operand or incorrect operand count leaves the compound uncovered.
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
valid run. For a successful single child with a listed bag, test the parent on the
joined rows. Use no enclosing row at the root. -/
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
      | some cmp =>
        let operands := children ()
        let alreadyReady := (operands.all (· == some .done)) && (q.bindWindow ctx.parameters).isSome
        let demand := if !alreadyReady &&
            (operands.length == cmp.rest.length + 1 &&
              cs.knownRanks ctx db initial (some cells) operands) then
          cmp.operandEnding ctx q cells operands (cs.rowsAt ctx db initial (some cells))
          else none
        demand.orElse fun _ => cmp.readEndings ctx q (cs.queries.any (fun child =>
          child.sources.any (·.source.isSubquery))) operands
      | none =>
        if q.skipsDerived ctx then some .done
        else if (q.bindWindow ctx.parameters).isNone && q.directProjection then some .mismatch
        else match cs with
          | .nil => some (q.leafEnding ctx db initial seed)
          | .cons child branches .nil => do
            let [j@⟨_, .subquery _ width, _⟩] := q.sources |
              q.uncoveredJoin ctx db initial (.cons child branches .nil) cells seed (children ())
            let ending ← (children ()).head?.join
            (q.singleSourceEnding ctx child ending).orElse fun _ =>
              if ending == .done then do
                let rows ← (.cons child branches .nil : Occurrences).firstRows ctx db initial
                  (some cells)
                return q.checkedBlockEnding ctx (j.derivedRows ctx width seed rows)
              else none
          | .cons child branches siblings =>
            q.uncoveredJoin ctx db initial (.cons child branches siblings) cells seed (children ())
    head :: ss.endings ctx db initial outer

/-- The readiness of a linked query. A missing answer preserves existing dispatch.
The uncertain ending refuses the query. A successful answer supplies a ranking, and
any other definite ending gives its error. Use no initial database for a single state. -/
def LinkedRoot.readiness {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) : Option RunEnd := do
  let sample ← root.run ctx db initial root.tree.sample
  if sample.ending == .done && !sample.hasRanking then none
  else if sample.ending == .may then some .may
  else (root.tree.endings ctx db initial none).head?.join

end Belay.Sqlite.Model.Resolved
