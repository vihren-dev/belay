module

import Belay.Sqlite.Model.Query.Calm.NestedReadiness
import Belay.Sqlite.Model.Query.Calm.QueryReadiness
import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import Belay.Sqlite.Model.Query.Eval.NestedCompound
import Belay.Sqlite.Model.Query.Eval.NestedRun
import Belay.Sqlite.Model.Query.Eval.QueryRun
import Belay.Sqlite.Model.Query.Eval.QueryWindow
import Belay.Sqlite.Model.Query.Eval.SubqueryContext
import Belay.Sqlite.Model.Query.Steps.NestedCheck
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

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

/-- Test a forest for success on arbitrary enclosing cells and context stacks.
A block with a literal window can read the seed alone or one successful derived source.
A compound with a literal window can combine successful terms without a sort.
These are sufficient conditions for the model. SQLite accepts other source shapes. -/
def Occurrences.totalStructure : Occurrences → Bool
  | .nil => true
  | .cons q cs ss =>
    q.limitParameter.isNone && q.offsetParameter.isNone &&
      (match q.compound with
      | some cmp => q.orderBy.isEmpty && cs.queries.length == cmp.rest.length + 1
      | none => q.safeOnAnyRows && q.withoutExpressionSubqueries && !q.decidingReads &&
        match q.sources, cs.queries with
        | [], [] | [⟨_, .subquery .., _⟩], [_] => true
        | _, _ => false) && cs.totalStructure && ss.totalStructure

/-- Test for the written-order sample of a sorted scalar or membership reader.
Each UNION ALL term supplies one literal row. The projection selects columns only.
An optional WHERE filter compares a source column with an enclosing column for equality.
The certificate can reorder a tie. The model uses this test for sample admission.
SQLite also accepts other queries, which can remain unmodeled. -/
def ExpressionBody.literalUnionRead (b : ExpressionBody) : Bool := Id.run do
  let q := b.query
  let [⟨.inner, .subquery .., none⟩] := q.sources | return false
  let .cons source terms .nil := b.children | return false
  let some cmp := source.compound | return false
  let uncut := fun (t : Query) => t.limit.isNone && t.offset == 0 &&
    t.limitParameter.isNone && t.offsetParameter.isNone
  let plain := fun (t : Query) => !t.aggregate && t.distinct.isNone && t.having.isNone &&
    t.groupBy.isEmpty && t.deciding.isNone
  let correlated := q.filter.all fun
    | .compare .eq _ (.column i) (.column j) _ => (i < q.outer) != (j < q.outer)
    | _ => false
  return b.reader != .existence && q.compound.isNone && plain q && correlated &&
    q.columns.all (· matches .scalar (.column _)) && !q.orderBy.isEmpty &&
    q.orderBy.all (fun t => t.key matches .expression (.column _) | .output _) &&
    source.orderBy.isEmpty && uncut source && !cmp.rest.isEmpty &&
    cmp.rest.all (·.1 == .unionAll) && terms.queries.all fun arm =>
      arm.compound.isNone && arm.sources.isEmpty && arm.filter.isNone && plain arm &&
        arm.orderBy.isEmpty && uncut arm && arm.columns.all (· matches .scalar (.literal _))

/-- Test whether all reads succeed on all enclosing rows and valid choices. For each leaf
body, check its structural ending on fixed cells or check that it is total for arbitrary
cells and reads only lower bodies. For a sorted literal union, check
{name}`Occurrences.totalStructure`. An empty descriptor list passes. -/
def ExpressionRoot.totalReads {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) : Bool :=
  let zero := subqueryContext base.clock base.counters base.parameters db p.subs initial 0
  p.expansion.bodies.all fun b => (b.children == .nil &&
    (b.fixedLeaf zero db initial ||
      b.query.totalLeaf db initial base.parameters (p.lowerIndex b.height))) ||
    (b.literalUnionRead && b.tree.totalStructure)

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
