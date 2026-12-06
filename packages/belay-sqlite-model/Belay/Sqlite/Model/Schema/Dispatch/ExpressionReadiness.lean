import Belay.Sqlite.Model.Schema.Dispatch.ExpressionTableRun
import Belay.Sqlite.Model.Schema.Dispatch.NestedReadiness

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- Check that a current or initial table source exists in its database. Other sources fail
this test. Use {lean}`none (α := Database)` when there is no initial database. -/
def QuerySource.presentTable (db : Database) (initial : Option Database) (j : QuerySource) : Bool :=
  match j.source with
  | .table i => (db.table i).isSome
  | .initialTable i => (initial.bind (·.table i)).isSome
  | .each .. | .subquery .. | .pragma _ => false

/-- Test a block on arbitrary enclosing rows. Its window must bind, its tables must exist,
and its expressions must use only total calls and permitted read indices. A sum or compound
fails this test. Use an always-true index test when all expression reads succeed. -/
def Query.totalLeaf (q : Query) (db : Database) (initial : Option Database)
    (parameters : List Value) (allowed : Nat → Bool) : Bool :=
  q.compound.isNone && (q.bindWindow parameters).isSome && q.sumFree &&
    q.sources.all (QuerySource.presentTable db initial) &&
    q.expressions.all (!·.any Expr.isFallibleCall) && !q.anyReader fun i _ => !allowed i

/-- Test whether every descriptor at the index has height below the bound. An unknown
index passes because it gives an empty input. For example, zero excludes all known indices. -/
def ExpressionRoot.lowerIndex {q : Query} (p : ExpressionRoot q) (n i : Nat) : Bool :=
  p.expansion.bodies.all fun b => b.index != i || b.height < n

/-- Check the structural ending of an independent block at height zero. It must have no
expression reads. Use the zero-depth context to check its fixed enclosing cells. -/
def ExpressionBody.fixedLeaf (b : ExpressionBody) (ctx : EvalContext) (db : Database)
    (initial : Option Database) : Bool :=
  b.height == 0 && b.lowest.isNone && b.query.compound.isNone &&
    b.query.withoutExpressionSubqueries && !b.query.decidingReads &&
    ((b.tree.endings ctx db initial (some [])).head?.join == some .done)

/-- Test whether all reads succeed on all enclosing rows and valid choices. For each leaf
body, check its structural ending on fixed cells or check that it is total for arbitrary
cells and reads only lower bodies. An empty table of descriptors passes. -/
def ExpressionRoot.totalReads {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) : Bool :=
  let zero := subqueryContext base.clock base.counters base.parameters db p.subs initial 0
  p.expansion.bodies.all fun b => b.children == .nil &&
    (b.fixedLeaf zero db initial ||
      b.query.totalLeaf db initial base.parameters (p.lowerIndex b.height))

/-- Classify the statement ending. Use structural readiness on a matching structural link.
A derived-source skip succeeds. A total leaf over successful reads succeeds, and a sample
with an uncertain ending gives {lean}`some RunEnd.may`. Other uncovered cases give
{lean}`none (α := RunEnd)`. Use an absent initial database for a single-state query. -/
def ExpressionRoot.readiness {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) : Option RunEnd :=
  if p.expansion.bodies.isEmpty && base.aggregates.isEmpty then do
    let r ← q.link? p.subs
    guard (r.children = p.expansion.children)
    r.readiness base db initial
  else if q.compound.isNone && q.skipsDerived base then some .done
  else if p.totalReads base db initial && p.expansion.children == .nil &&
      q.totalLeaf db initial base.parameters (fun _ => true) then some .done
  else if (p.run base db initial p.sample).any (·.ending == .may) then some .may else none

end Belay.Sqlite.Model.Resolved
