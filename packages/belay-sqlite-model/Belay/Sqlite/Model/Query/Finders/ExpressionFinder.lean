module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Certificates.Exec
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Finders.BlockFinder
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
import Belay.Sqlite.Model.Query.Eval.CompoundExecution
import Belay.Sqlite.Model.Query.Eval.NestedExecution
import Belay.Sqlite.Model.Query.Eval.PossibleSources
import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import Belay.Sqlite.Model.Query.Eval.QueryOutputs
import Belay.Sqlite.Model.Query.Steps.ExpressionListings

public section

set_option doc.verso true

/-! Proposals for the source queries and compound operators of a linked root. -/

namespace Belay.Sqlite.Model.Resolved
open Bags Certificates

/-- Propose representative arrangements for each written operator. Each step reads the
rows selected by the preceding steps. UNION ALL has only its default choice. -/
private def compoundCandidates (cols : List Collation) (read : Nat → List (List Value)) :
    (terms : List (CompoundOperator × Nat)) → List (List Value) →
      Proposals (List (List Value) × CompoundChoices (compoundOperators terms))
  | [], left => .ofList [(left, ())]
  | (op, i) :: rest, left =>
    let right := read i
    let candidates : (o : CompoundOperator) → Proposals (OperatorChoice o)
      | .unionAll => .ofList [()]
      | .union => representativeOrders (sameOutput cols) (fun _ => false) (left ++ right)
      | .except | .intersect => representativeOrders (sameOutput cols) (fun _ => false) left
    (candidates op).flatMap fun choice =>
      (compoundCandidates cols read rest (op.combine cols left right choice)).map
        fun (rows, choices) => (rows, choice, choices)

/-- Propose choices for a compound on the selected operand rows. Each set operation
proposes representatives before the bound window proposes tie arrangements. -/
private def Compound.nodeCandidates (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (Option NestedResult)) :
    Proposals (BlockCertificate × CompoundChoices (compoundOperators cmp.rest)) :=
  let read := fun (i : Nat) => (children[i]?.join.map (·.groups.flatten)).getD []
  let terms := numberTerms (compoundOperators cmp.rest) 1
  let (skip, keep) := q.boundWindow ctx
  (compoundCandidates cmp.collations read terms.val (read 0)).flatMap fun (rows, ops) =>
    let groups := Ranked.rankLists q.recordOrder (rows.map (q.compoundRecord ctx outer))
    (cutTieCandidates skip keep groups).map fun ties => (⟨[], none, ties⟩, terms.property ▸ ops)

/-- Read each requested expression directly from a result column. Keep the column positions
of the inner query, including hidden cells between two visible cells.
Supply an empty list for a projection with no reads. -/
def Query.projectHint (q : Query) (hint : FinderHint) (reads : List Expr) : FinderHint :=
  hint.filterMap fun row =>
    let cells := reads.map fun e => q.columns.zipIdx.findSome? fun (out, i) =>
      if out == .scalar e then row[i]?.join else none
    if cells.any Option.isSome then some cells else none

/-- The hint for each structural occurrence in source or compound order. For example, a
derived column after a table starts after that table's cells. An empty hint skips decoding. -/
def Query.childHints (q : Query) (db : Database) (initial : Option Database)
    (hint : FinderHint) : List (Nat × FinderHint) := Id.run do
  if let some cmp := q.compound then
    return (cmp.first, hint) :: cmp.rest.map fun (op, i) =>
      (i, if op == .unionAll || op == .union then hint else [])
  let mut start := some q.outer
  let mut children := []
  for join in q.sources do
    let width := match join.source with
      | .table i => (db.table i).map (·.shape.columns.length)
      | .rowidTable i => (db.table i).map (fun t => t.shape.columns.length + 1)
      | .initialTable i => (initial.bind (·.table i)).map (·.shape.columns.length)
      | .each .. => some eachWidth
      | .pragma p => some p.width
      | .subquery _ n => some n
    if let .subquery i n := join.source then
      let cells := start.elim [] fun k => (List.range n).map fun j => Expr.column (k + j)
      children := (i, q.projectHint hint cells) :: children
    start := Nat.add <$> start <*> width
  return children.reverse

/-- Propose a certificate for every sibling. Select the child certificates first, join
their actual rows, then run the block finder on those rows. Each candidate is combined
with the remaining siblings in depth-first order. Supply one hint per sibling, or an empty
list for enumeration. -/
def Occurrences.proposals (ctx : EvalContext) (db : Database) (initial : Option Database)
    : (t : Occurrences) → List FinderHint → Option (List Value) → Proposals t.Cert
  | .nil, _, _ => .ofList [()]
  | .cons q cs ss, hints, outer =>
    let hint := hints.headD []
    let children := if hint.isEmpty then [] else (q.childHints db initial hint).map Prod.snd
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let seed : SourceRows :=
      { rows := [cells], width := cells.length, outer := cells, fault := .none }
    (cs.proposals ctx db initial children (some cells)).flatMap fun child =>
      let runs := cs.run ctx db initial child (some cells)
      let nodes : Proposals (NodeChoices q) := match h : q.compound with
        | some cmp => (cmp.nodeCandidates ctx q cells runs).map fun (b, ops) =>
          (b, by simpa only [h, Option.map_some, Option.getD_some] using ops)
        | none =>
          let source := q.joinOccurrences ctx db initial q.sources (cs.queries.zip runs) seed
          let blocks := match source with
            | some (.ok src) => q.proposalsWithHint ctx src.rows hint
            | none | some (.error _) => .ofList [{}]
          blocks.map fun b => (b, CompoundChoices.sample _)
      nodes.flatMap fun node =>
        (ss.proposals ctx db initial hints.tail outer).map fun siblings => (node, child, siblings)

/-- Search for a certificate of a linked SELECT. The first check uses the sample.
Each further check validates a whole tree with {name}`LinkedRoot.check`. The limit
bounds the total number of checks across all occurrences. For example, a limit of
one checks only the sample. A direct projection passes its visible cells to the child. -/
def LinkedRoot.findCertificate {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (result : Ranked (List Value)) (limit : Nat) :
    SearchOutcome root.tree.Cert :=
  let candidates := Proposals.cons root.tree.sample fun _ =>
    root.tree.proposals ctx db initial [.ofResult result] none
  candidates.search (fun c => root.check ctx db initial c result) limit

/-! Search for shared expression entries and the structural choices of the root.
The structural finder supplies each inner certificate. The enclosing run supplies its key. -/

/-- Position of a checked descriptor and its normalized enclosing cells. -/
private abbrev Key {q : Query} (p : ExpressionRoot q) :=
  Fin p.expansion.bodies.length × Option (List Value)

/-- A taller body can read an entry for a smaller body when it makes its proposals. -/
private def bodyHeight {q : Query} {p : ExpressionRoot q} (k : Key p) : Nat :=
  p.expansion.bodies[k.1].height

/-- Find keys in block expressions on their input rows. The filter can also read the
empty row. Kept expressions read the filtered rows and the empty aggregate group. -/
private def blockKeys {q : Query} (p : ExpressionRoot q) (ctx : EvalContext) (block : Query)
    (rows : List (List Value)) : List (Key p) :=
  let keys := fun (exprs : List Expr) (inputs : List (List Value)) =>
    (List.finRange p.expansion.bodies.length).flatMap fun pos =>
      let b := p.expansion.bodies[pos]
      if exprs.any (fun e => e.any (fun n => n.reader?.any (·.1 == b.index))) then
        inputs.map fun row => (pos, b.cells row)
      else []
  keys block.filter.toList ([] :: rows) ++ keys (block.keptExpressions ++ block.decidingOperands)
    (filtered ctx block rows ++ if block.aggregate then [[]] else [])

/-- Collect keys from each joined block at its supplied depth and structural choices.
A skipped derived source contributes no keys. -/
private def forestKeys {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) : (forest : Occurrences) → forest.Cert → EvalContext →
    List EvalContext → Option (List Value) → List (Key p)
  | .nil, _, _, _, _ => []
  | .cons block cs ss, c, ctx, lower, outer =>
    let cells := outer.elim [] (outerCells block.outer)
    let rest := forestKeys p db initial ss c.2.2 ctx lower outer
    if block.skipsDerived ctx then rest else
    let childCtx := lower.headD ctx
    let runs := cs.run childCtx db initial c.2.1 (some cells) (some lower.tail)
    let localKeys := match block.joinOccurrences ctx db initial block.sources (cs.queries.zip runs)
        { rows := [cells], width := cells.length, outer := cells, fault := .none } with
      | some (.ok src) => blockKeys p ctx block src.rows
      | _ => []
    localKeys ++ forestKeys p db initial cs c.2.1 childCtx lower.tail (some cells) ++ rest

/-- Follow discovered expression keys into their bodies. At each key use the structural
choices from the current proposal, or the sample for an omitted entry. -/
private def reachable {q : Query} (p : ExpressionRoot q) (base : EvalContext) (db : Database)
    (initial : Option Database) (table : ExpressionTable p) : Nat → List (Key p) → List (Key p)
  | 0, _ => []
  | n+1, keys =>
    let unique := keys.eraseDups
    unique ++ reachable p base db initial table n (unique.flatMap fun (pos, cells) =>
      let b := p.expansion.bodies[pos]
      let inner := (table.findSome? fun entry =>
        if h : entry.body = pos then
          if entry.cells == cells then
            some (cast (congrArg (fun i => p.expansion.bodies[i].tree.Cert) h) entry.inner)
          else none
        else none).getD b.tree.sample
      let ls := p.levels base db initial table b.height
      forestKeys p db initial b.tree inner (ls.headD base) ls.tail (some (cells.getD [])))

/-- Each different member of the first nonempty group can supply the scalar value.
Membership and existence use only the selected structural certificate. -/
private def picks (groups : List (List (List Value))) : (r : ExpressionReader) → Proposals r.Pick
  | .scalar =>
    match groups.find? (!·.isEmpty) with
    | none => .ofList [none]
    | some g => .ofList (g.eraseDups.map some)
  | .membership | .existence => .ofList [()]

/-- Compare the operator choices in two proposals for the same compound. -/
@[instance_reducible] private def compoundBEq :
    (ops : List CompoundOperator) → BEq (CompoundChoices ops)
  | [] => inferInstanceAs (BEq Unit)
  | op :: rest =>
    letI := compoundBEq rest
    letI : BEq (OperatorChoice op) := by cases op <;> unfold OperatorChoice <;> infer_instance
    inferInstanceAs (BEq (OperatorChoice op × CompoundChoices rest))

/-- Compare structural choices so that repeated body proposals supply an entry only once. -/
@[instance_reducible] private def certBEq : (t : Occurrences) → BEq t.Cert
  | .nil => inferInstanceAs (BEq Unit)
  | .cons q cs ss =>
    let ops := compoundOperators ((q.compound.map (·.rest)).getD [])
    let opEq := compoundBEq ops
    letI := certBEq cs
    letI := certBEq ss
    ⟨fun (a, c, s) (b, d, t) => a.1 == b.1 && opEq.beq a.2 b.2 && c == d && s == t⟩

/-- Follow visible cells through structural children and direct scalar reads. Collect hints
by statement index so an entry can use cells exposed through more than one parent. -/
private def expressionHints (db : Database) (initial : Option Database) (subs : List Query) :
    Nat → Query → FinderHint → List (Nat × FinderHint)
  | 0, _, _ => []
  | n+1, q, hint =>
    if hint.isEmpty then [] else
    let reads := q.columns.filterMap fun
      | .scalar (.subquery i) => some i
      | _ => none
    let direct := reads.eraseDups.map fun i => (i, q.projectHint hint [.subquery i])
    direct ++ ((q.childHints db initial hint ++ direct).flatMap fun (i, cells) =>
      (subs[i]?.map fun child => expressionHints db initial subs n child cells).getD [])

/-- Propose structural choices and scalar picks for one key in the current table context. -/
private def entries {q : Query} (p : ExpressionRoot q) (base : EvalContext) (db : Database)
    (initial : Option Database) (hint : FinderHint) (table : ExpressionTable p)
    (key : Key p) : Proposals (ExpressionEntry p) :=
  let b := p.expansion.bodies[key.1]
  let ls := p.levels base db initial table b.height
  letI := certBEq b.tree
  let choices := b.tree.proposals (ls.headD base) db initial [hint] (some (key.2.getD []))
  (choices.eraseDupsFrom []).flatMap fun c =>
    let groups := (b.run ls db initial key.2 c).map (·.groups)
    (picks (groups.getD []) b.reader).map fun pick => ⟨key.1, key.2, c, pick⟩

/-- Pair each fresh key with the fresh keys that precede it. -/
private def selections {α : Type} (passed : List α) : List α → Proposals (α × List α)
  | [] => .nil
  | k :: rest => .cons (k, passed) fun _ => selections (k :: passed) rest

/-- Try each root choice on this table. Extend the table at each fresh key only once,
even if several root choices expose the same key. -/
private def rootCandidates {q : Query} (p : ExpressionRoot q) (table : ExpressionTable p)
    (keys : p.tree.Cert → List (Key p))
    (extend : Key p → List (Key p) → Proposals p.Cert) (seen : List (Key p)) :
    Proposals p.tree.Cert → Proposals p.Cert
  | .nil => .nil
  | .cons c tail => .cons (c, table) fun _ =>
    let fresh := (keys c).filter fun k => !seen.contains k
    ((selections [] fresh).flatMap fun (k, passed) =>
      let inherited := seen.filter fun earlier => bodyHeight earlier ≤ bodyHeight k
      extend k (passed ++ inherited)).append fun _ =>
        rootCandidates p table keys extend (fresh ++ seen) (tail ())

/-- Try each root choice with the current table. After each entry, discover keys again
so a changed predicate can expose another read. Try keys of smaller body height first,
in discovery order for equal heights. A taller body's proposals can then read entries
of smaller bodies. When a new key appears, a taller key that an earlier branch
passed over can now use the new entry. Keys already in the table stay fixed.
The depth bound limits the number of explicit entries in one proposal. -/
private def candidates {q : Query} (p : ExpressionRoot q) (base : EvalContext) (db : Database)
    (initial : Option Database) (rootHint : FinderHint) (hintFor : Nat → FinderHint) :
    Nat → ExpressionTable p → List (Key p) → Proposals p.Cert
  | depth, table, excluded =>
    let ls := p.levels base db initial table p.subs.length
    let ctx := { ls.headD base with aggregates := base.aggregates }
    let roots := p.tree.proposals ctx db initial [rootHint] none
    match depth with
    | 0 => roots.map fun c => (c, table)
    | n+1 =>
      let keys := fun c =>
        let direct := forestKeys p db initial p.tree c ctx ls.tail none
        let found := reachable p base db initial table p.subs.length direct
        let missing := found.eraseDups.filter fun k =>
          !table.any (fun e => e.body == k.1 && e.cells == k.2)
        stableSort (fun a b => bodyHeight a ≤ bodyHeight b) missing
      rootCandidates p table keys (fun k passed =>
        (entries p base db initial (hintFor p.expansion.bodies[k.1].index) table k).flatMap fun e =>
          candidates p base db initial rootHint hintFor n (e :: table) passed) excluded roots

/-- Search for a certificate of a ranked result with shared expression reads. Check the
sample first. Each further proposal must pass {name}`ExpressionRoot.check` under the same
limit. The limit bounds both the number of checks and the number of explicit entries per
proposal. For example, one check tries only the sample. A missed witness can be supplied
directly to the check. A scalar read in a result column passes that column to its body. -/
def ExpressionRoot.findCertificate {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (wanted : Ranked (List Value)) (limit : Nat) :
    SearchOutcome p.Cert :=
  let proposals := Proposals.cons p.sample fun _ =>
    let rootHint := FinderHint.ofResult wanted
    let hints := expressionHints db initial p.subs p.subs.length q rootHint
    let hintFor := fun i => (hints.filter (·.1 == i)).flatMap Prod.snd
    candidates p base db initial rootHint hintFor limit [] []
  proposals.search (fun c => p.check base db initial c wanted) limit

end Belay.Sqlite.Model.Resolved
