module

import Belay.Sqlite.Model.Certificates.Certainty
import Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import Belay.Sqlite.Model.Query.Calm.QueryReadiness
import Belay.Sqlite.Model.Query.Calm.SingleRanking
import Belay.Sqlite.Model.Query.Calm.StatementClock
import Belay.Sqlite.Model.Query.Eval.CompoundChoices
import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import Belay.Sqlite.Model.Query.Eval.NestedRun
import Belay.Sqlite.Model.Query.Eval.QueryEval
import Belay.Sqlite.Model.Query.Eval.QueryResults
import Belay.Sqlite.Model.Query.Eval.QueryRun
import Belay.Sqlite.Model.Query.Eval.QueryWindow
import Belay.Sqlite.Model.Query.Eval.SubqueryContext
import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import Belay.Sqlite.Model.Query.Steps.SourceKind
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Check the set operators on the sample at this occurrence. An unordered window on a
set operation must select the same visible rows at either cut. -/
private def Compound.admits (ctx : EvalContext) (q : Query) (cmp : Compound)
    (operands : List (Option NestedResult)) : Bool := Id.run do
  let read := fun (i : Nat) => ((operands[i]?).join.map (·.groups.flatten)).getD []
  let terms := (numberTerms (compoundOperators cmp.rest) 1).val
  let some rows := certainCompoundRows cmp.collations read terms (read 0) | return false
  let some bound := q.bindWindow ctx.parameters | return true
  return !q.orderBy.isEmpty || cmp.rest.all (·.1 == .unionAll) ||
    Certificates.windowCertain bound.offset bound.limit [rows]

/-- Test the sample inputs at each occurrence. A parent aggregate or window can read the
order of a DISTINCT child. A set operation checks the spelling of each representative.
Use no enclosing row at the root. -/
def Occurrences.admits (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → Bool → Bool
  | .nil, _, _ => true
  | .cons q cs ss, outer, readsOrder =>
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let inputs := cs.run ctx db initial cs.sample (some cells)
    let localTest := match q.compound with
      | some cmp => cmp.admits ctx q inputs
      | none =>
        !readsOrder || q.distinct.isNone ||
          match q.joinOccurrences ctx db initial q.sources (cs.queries.zip inputs)
              { rows := [cells], width := cells.length, outer := cells, fault := .none } with
          | some (.ok src) => (q.bindWindow ctx.parameters).all
              (fun bound => bound.distinctRecordsCertain ctx src.rows)
          | _ => false
    localTest && cs.admits ctx db initial (some cells)
      (readsOrder || q.aggregate || (q.bindWindow ctx.parameters).any
        (fun b => b.limit.isSome || b.offset != 0)) && ss.admits ctx db initial outer readsOrder

/-- The raw scalar flag checks the leading cells of a plain scan. Its membership and
existence observations are fixed. Such blocks have no aggregate, representative choice
or window. A derived source, table function or compound needs the linked checks. -/
def Query.plainScan (q : Query) : Bool :=
  !q.aggregate && q.compound.isNone && q.distinct.isNone && q.groupBy.isEmpty &&
    q.having.isNone && q.orderBy.isEmpty && q.limit.isNone && q.limitParameter.isNone &&
    q.offset == 0 && q.offsetParameter.isNone && q.deciding.isNone &&
    q.sources.all fun j => j.condition.isNone &&
      (j.source matches .table _ | .initialTable _)

/-- The nonemptiness of an uncut set operation on fixed term bags does not depend on
which representative the operation returns. Require plain leaf terms without readers.
This test also admits simple leaves outside a set operation. -/
def Query.existenceInputs (q : Query) (subs : List Query) : Bool :=
  !q.anyReader (fun _ r => r != .existence) && subs.all fun t =>
    t.withoutExpressionSubqueries &&
      if t.compound.isSome then
        t.orderBy.isEmpty && t.limit.isNone && t.limitParameter.isNone &&
          t.offset == 0 && t.offsetParameter.isNone &&
          t.childIndices.all (fun i => (subs[i]?).any Query.plainScan)
      else t.plainScan

/-- An unwindowed leaf with count aggregates has a fixed observation when the
predicate on each group reads only aggregate values and constants. For existence,
the projected cells do not matter. For other readers, require one group and
projected values independent of the representative row. -/
def Query.fixedCountRead (q : Query) (existence : Bool) : Bool :=
  let noColumn := fun (e : Expr) => !e.any (· matches .column _)
  let count := fun (a : Aggregate) => a matches .countRows | .count _
  q.aggregate && q.compound.isNone && q.distinct.isNone && q.deciding.isNone &&
    q.orderBy.isEmpty && q.limit.isNone && q.limitParameter.isNone &&
    q.offset == 0 && q.offsetParameter.isNone && q.withoutExpressionSubqueries &&
    q.sources.all (fun j => j.condition.isNone && (j.source matches .table _ | .initialTable _)) &&
    q.aggregates.all count && q.having.all noColumn && (existence || q.groupBy.isEmpty) &&
    q.columns.all fun
      | .aggregate call => count call
      | .scalar e => existence || noColumn e

/-- Check whether all blocks use raw certainty flags for every choice they can observe.
A real fault still goes through block readiness. An inner fallible call can need the
linked readiness test even on an input for which the call succeeds. -/
def Query.plainScans (q : Query) (subs : List Query) : Bool :=
  q.plainScan && (subs.all Query.plainScan || q.existenceInputs subs ||
    subs.all (·.fixedCountRead (!q.anyReader fun _ r => r != .existence))) &&
    subqueriesPlain (q.nestedSubqueries subs)

/-- A direct table DISTINCT visits the single projected column in stored order.
The collation of that column determines its equivalence classes. -/
def Query.scanSpelling (q : Query) (db : Database) (reader : ExpressionReader) : Bool :=
  q.filter.isNone && q.orderBy.isEmpty && q.groupBy.isEmpty && q.having.isNone &&
    !q.aggregate && q.compound.isNone && q.limit.isNone && q.limitParameter.isNone &&
    q.offset == 0 && q.offsetParameter.isNone &&
    match q.sources, q.columns, q.distinct with
    | [⟨.inner, .table pos, none⟩], [.scalar (.column col)], some [coll] =>
      col ≥ q.outer && (db.table pos).any fun t =>
        let index := col - q.outer
        (t.shape.columns[index]?).any (·.collation == coll) &&
          let vals := (sourceRows t).map (·.getD index .null)
          vals.all fun a => vals.all fun b =>
            if coll.compare a b == .eq then a == b || (a matches .text _) && (b matches .text _)
            else reader != .scalar
    | _, _, _ => false

/-- A scalar observes the leading cell. Membership observes order only when the bound
window can discard candidates. Existence does not read candidate order. -/
private def ExpressionBody.readsOrder (b : ExpressionBody) (ctx : EvalContext) : Bool :=
  b.reader == .scalar || (b.reader == .membership &&
    (b.query.bindWindow ctx.parameters).any fun w => w.limit.isSome || w.offset != 0)

/-- Check the observation of a body on a normalized enclosing row. Fixed rankings
suffice for membership and existence. A scalar also needs equal first cells throughout
the leading group. For an uncut existence test, removing duplicate records preserves
emptiness. -/
def ExpressionBody.fixed (b : ExpressionBody) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (outer : List Value) : Bool := Id.run do
  let cells := (b.cells outer).getD []
  if b.reader == .existence && b.query.sumFree && b.children == .nil && b.query.compound.isNone &&
      b.query.having.isNone && (b.query.bindWindow ctx.parameters).any (·.offset == 0) then
    return true
  unless b.tree.admits ctx db initial (some cells) (b.readsOrder ctx) do return false
  let some [rank] := b.tree.onlyRankings ctx db initial (some cells) | return false
  if b.reader != .scalar then return true
  return (rank.canon.head?.map (·.sample rowOrder)).all fun rows =>
    Certificates.allEqual (rows.map List.head?)

/-- Test expression reads at every structural occurrence. Children use the next lower
context. A skipped source supplies no keys. Each reached block checks its own rows. -/
def Occurrences.checkReads (db : Database) (initial : Option Database)
    (test : EvalContext → List Expr → List (List Value) → Bool) :
    Occurrences → EvalContext → List EvalContext → Option (List Value) → Bool
  | .nil, _, _, _ => true
  | .cons block cs ss, ctx, lower, outer =>
    let cells := outer.elim [] (outerCells block.outer)
    let seed : SourceRows :=
      { rows := [cells], width := cells.length, outer := cells, fault := .none }
    let childCtx := lower.headD ctx
    let children := cs.run childCtx db initial cs.sample (some cells) (some lower.tail)
    let joins := cs.queries.zip children
    let localTest := if !block.anyReader (fun _ _ => true) then true
      else if block.compound.isSome then
        test ctx (block.orderBy.flatMap (·.key.expressions)) [cells]
      else match block.joinOccurrences ctx db initial block.sources joins seed with
      | some (.ok src) =>
        test ctx block.filter.toList ([] :: src.rows) &&
          test ctx (block.keptExpressions ++ block.decidingOperands)
            (filtered ctx block src.rows ++ if block.aggregate then [[]] else []) &&
          block.sources.zipIdx.all fun (j, i) =>
            if j.expressions.any (·.any Expr.namesSubquery) then
              let priorSources := block.sources.take i
              let n := (priorSources.filter (·.source.isSubquery)).length
              match block.joinOccurrences ctx db initial priorSources (joins.take n) seed with
              | some (.ok prior) => test ctx j.expressions prior.rows
              | _ => false
            else true
      | _ => false
    (block.skipsDerived ctx || (localTest &&
      cs.checkReads db initial test childCtx lower.tail (some cells))) &&
      ss.checkReads db initial test ctx lower outer

/-- Check each descriptor where a block reads it. At a fixed key the scalar head, the
membership bag or emptiness must be invariant. For a sample, a spelling choice may pass.
A sorted literal union can supply a sample after its structural checks pass.
An already modeled aggregate can supply a sample when its argument order changes. -/
def ExpressionRoot.checkBodies {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (allowSample old : Bool) :
    Nat → EvalContext → List Expr → List (List Value) → Bool
  | 0, _, exprs, _ => !exprs.any (·.any Expr.namesSubquery)
  | n+1, _, exprs, rows =>
    p.expansion.bodies.all fun b =>
      !exprs.any (fun e => e.any (fun node => node.reader?.any (·.1 == b.index))) ||
      (rows.map b.cells).eraseDups.all fun cells =>
        let ls := p.levels base db initial [] b.height
        let ctx := ls.headD base
        let admitted := (b.literalUnionRead &&
          b.tree.admits ctx db initial (some (cells.getD [])) (b.readsOrder ctx)) ||
          b.query.scanSpelling db b.reader ||
          (old && b.query.aggregate && b.query.groupBy.isEmpty && b.query.having.isNone &&
            b.query.distinct.isNone)
        (b.fixed ctx db initial (cells.getD []) || allowSample && admitted) &&
          b.tree.checkReads db initial (p.checkBodies base db initial allowSample old n) ctx
            ls.tail (some (cells.getD []))

end Belay.Sqlite.Model.Resolved
