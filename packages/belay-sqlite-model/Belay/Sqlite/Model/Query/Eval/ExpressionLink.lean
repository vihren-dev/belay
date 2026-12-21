module

import Belay.Sqlite.Model.Query.Eval.SubqueryContext
import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Link structural and expression reads of a resolved statement to finite choices. -/

namespace Belay.Sqlite.Model.Resolved

/-- The observation an expression makes of its subquery. -/
inductive ExpressionReader where
  /-- Read the first cell of a selected first-group row. -/
  | scalar
  /-- Test the candidate first cells for membership. -/
  | membership
  /-- Test whether any row exists. -/
  | existence
  deriving DecidableEq, BEq

/-- The three observations the linker checks at each potential expression index. -/
def ExpressionReader.all : List ExpressionReader := [.scalar, .membership, .existence]

/-- The indexed read at this node. Its operands can have further reads. -/
def Expr.reader? : Expr → Option (Nat × ExpressionReader)
  | .subquery i => some (i, .scalar)
  | .inQuery _ i .. => some (i, .membership)
  | .exists i => some (i, .existence)
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull ..
  | .arithmetic .. | .cast .. | .coalesce .. | .json .. | .now _ | .date .. | .scalar ..
  | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => none

/-- Whether a node anywhere in a query reads an index and reader satisfying the test. -/
def Query.anyReader (q : Query) (test : Nat → ExpressionReader → Bool) : Bool :=
  (q.expressions ++ q.decidingOperands).any fun e =>
    e.any fun n => n.reader?.any fun (i, r) => test i r

/-- A reachable expression body with its structural children and correlation summary.
The height counts indexed edges below this body, including structural edges. -/
structure ExpressionBody where
  /-- The statement-wide index in the resolved list. -/
  index : Nat
  /-- The observation at this index. -/
  reader : ExpressionReader
  /-- The resolved body. -/
  query : Query
  /-- The structural children from the expansion of this body. -/
  children : Occurrences
  /-- The lowest enclosing cell read in this body or its descendants, if any. -/
  lowest : Option Nat
  /-- The longest path from this body to a descendant. -/
  height : Nat

/-- The forest whose certificate supplies this body's structural choices. -/
abbrev ExpressionBody.tree (b : ExpressionBody) := Occurrences.cons b.query b.children .nil

/-- The key component for an outer row. An independent body shares one entry.
A dependent body keeps the whole prefix, padded in the same way as a source lookup. -/
def ExpressionBody.cells (b : ExpressionBody) (row : List Value) : Option (List Value) :=
  b.lowest.map fun _ => outerCells b.query.outer row

/-- The structural expansion, transitive reads and height of a query. -/
structure ExpressionExpansion where
  /-- Immediate structural occurrences and their descendants, in source or term order. -/
  children : Occurrences
  /-- Reachable expression reads, including those inside structural children. -/
  bodies : List ExpressionBody
  /-- The least enclosing cell read by this subtree. -/
  lowest : Option Nat
  /-- Maximum number of indexed edges below the root. -/
  height : Nat

/-- Expand both kinds of edges under one bound. Check each scalar or membership reader for
one result column. Require one name per column of a block and the same number of names on
each term of a compound as on its parent, so the names give the result width. A shared index
must have one reader kind. SQLite accepts subqueries in ON conditions. The model declines
them because the block fault check cannot inspect rows that the join rejects.
At zero depth only a leaf can expand. Supply the number of bodies as
the bound for a resolved statement. -/
def Query.expandReaders? (subs : List Query) (fuel : Nat) (q : Query) :
    Option ExpressionExpansion := do
  guard (!q.sources.any fun j => j.condition.any (·.any Expr.namesSubquery))
  guard (!q.anyReader fun i _ => i ≥ subs.length)
  let edges := q.childIndices
  let readers := (List.range subs.length).flatMap fun i =>
    ExpressionReader.all.filterMap fun r =>
      if q.anyReader (fun j k => i == j && r == k) then some (i, r) else none
  let indices := (edges ++ readers.map Prod.fst).eraseDups
  let visit := fun i => do
    let child ← subs[i]?
    match fuel with
    | 0 => none
    | n + 1 => return (i, child, ← child.expandReaders? subs n)
  let parts ← indices.mapM visit
  let find := fun i => (parts.find? fun p => p.1 == i).map Prod.snd
  let children ← edges.mapM fun i => do
    let (child, desc) ← find i
    return (child, desc.children)
  let direct ← readers.mapM fun (index, reader) => do
    let (query, desc) ← find index
    guard (reader == .existence || query.names.length == 1)
    return ({ index, reader, query, children := desc.children,
              lowest := desc.lowest, height := desc.height } : ExpressionBody)
  let bodies := direct ++ parts.flatMap (·.2.2.bodies)
  guard (bodies.all fun b => bodies.all fun c => b.index != c.index || b.reader == c.reader)
  guard (q.compound.isSome || q.names.length == q.columns.length)
  guard (q.compound.isNone || children.all fun (term, _) => term.names.length == q.names.length)
  let below := parts.foldl (fun low p => minPosition low p.2.2.lowest) none
  let lowest := (q.expressions ++ q.decidingOperands).foldl
    (fun low e => minPosition low (e.lowestRead {})) below
  return {
    children := .ofChildren children, bodies := bodies.eraseDupsBy (fun b c => b.index == c.index),
    lowest := lowest.filter (· < q.outer), 
    height := parts.foldl (fun h p => max h (p.2.2.height + 1)) 0 }
termination_by fuel

/-- The maximum number of query levels in a forest. Siblings have the same depth. -/
def Occurrences.height : Occurrences → Nat
  | .nil => 0
  | .cons _ cs ss => max (cs.height + 1) ss.height

/-- Use the structural link when it covers the statement and no deciding operand names
a subquery. Otherwise expand the readers so that a deciding read gets its descriptor. -/
def Query.expressionExpansion? (q : Query) (subs : List Query) : Option ExpressionExpansion :=
  match q.link? subs with
  | some root =>
    if (q :: subs).any Query.decidingReads then
      q.expandReaders? subs subs.length
    else some ⟨root.children, [], none, root.children.height⟩
  | none => q.expandReaders? subs subs.length

/-- A descriptor agrees with the resolved statement when all four conditions hold.

* The body list at its index contains its query.
* {name}`Query.expand?` on that query and list gives precisely its {name}`ExpressionBody.tree`.
* Its height is strictly less than the length of the body list.
* Every position in its optional lowest read is strictly less than {name}`Query.outer` for
  its query. An absent position imposes no bound. -/
def ExpressionBody.Checked (subs : List Query) (b : ExpressionBody) : Prop :=
  subs[b.index]? = some b.query ∧ b.query.expand? subs = some b.tree ∧
  b.height < subs.length ∧ ∀ pos ∈ b.lowest, pos < b.query.outer

/-- Decide descriptor agreement by lookup, bounded expansion and numeric comparisons. -/
@[no_expose] instance (subs : List Query) (b : ExpressionBody) : Decidable (b.Checked subs) := by
  unfold ExpressionBody.Checked
  infer_instance

/-- A resolved query linked to the checked reachable bodies. The equality records the bound,
reader and expansion checks. Use an empty query list for a statement without subqueries. -/
structure ExpressionRoot (q : Query) where
  /-- Flat resolver output, excluding the root. -/
  subs : List Query
  /-- The expanded structural occurrences and expression bodies. -/
  expansion : ExpressionExpansion
  /-- The bounded linker produced this expansion from these bodies. -/
  linked : q.expressionExpansion? subs = some expansion
  /-- Each reachable expression body agrees with both lookups and fits the depth bound. -/
  checked : ∀ b ∈ expansion.bodies, b.Checked subs

/-- Link all reachable structural and expression reads of a resolved query. -/
def Query.linkReaders? (q : Query) (subs : List Query) : Option (ExpressionRoot q) :=
  match h : q.expressionExpansion? subs with
  | none => none
  | some e =>
    if ok : ∀ b ∈ e.bodies, b.Checked subs then some ⟨subs, e, h, ok⟩ else none

/-- Select the expression link when its body list or the inherited aggregate scope is
nonempty. A fresh context with no subqueries always takes the ordinary block path. -/
def Query.readerRoot? (q : Query) (subs : List Query) (ctx : EvalContext) :
    Option (ExpressionRoot q) := do
  guard (!(subs.isEmpty && ctx.aggregates.isEmpty))
  let p ← q.linkReaders? subs
  guard (!(p.expansion.bodies.isEmpty && ctx.aggregates.isEmpty))
  return p

/-- A scalar entry can choose a row. Other readers need only the structural certificate. -/
@[expose] def ExpressionReader.Pick : ExpressionReader → Type
  | .scalar => Option (List Value)
  | .membership | .existence => Unit

-- Keep the index proofs in the constructor type. A private auxiliary proof
-- would change the kernel signature of both dependent fields (ADR 0036 D6.2).
set_option backward.proofsInPublic true in
/-- An explicit choice for one reachable body. An independent body has no outer cells
in its key. A dependent body's key must match its resolved width. -/
structure ExpressionEntry {q : Query} (root : ExpressionRoot q) where
  /-- The position of the descriptor in the checked expansion. -/
  body : Fin root.expansion.bodies.length
  /-- The normalized outer cells, or none for an independent read. -/
  cells : Option (List Value)
  /-- The structural choices for this body at this key. -/
  inner : root.expansion.bodies[body].tree.Cert
  /-- The selected row for a scalar read, or unit for the other readers. -/
  pick : root.expansion.bodies[body].reader.Pick

/-- Finite choices for a statement. Use the empty list for sample choices at every read. -/
abbrev ExpressionTable {q : Query} (root : ExpressionRoot q) := List (ExpressionEntry root)

end Belay.Sqlite.Model.Resolved
