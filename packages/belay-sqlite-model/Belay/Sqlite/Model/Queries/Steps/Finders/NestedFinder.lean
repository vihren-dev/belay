import Belay.Sqlite.Model.Queries.Steps.Finders.BlockFinder
import Belay.Sqlite.Model.Queries.Evaluation.NestedCheck

set_option doc.verso true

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

/-- Propose a certificate for every sibling. Select the child certificates first, join
their actual rows, then run the block finder on those rows. Each candidate is combined
with the remaining siblings in depth-first order. Use no enclosing row at the root. -/
def Occurrences.proposals (ctx : EvalContext) (db : Database) (initial : Option Database)
    (result : Ranked (List Value)) : (t : Occurrences) → Option (List Value) → Proposals t.Cert
  | .nil, _ => .ofList [()]
  | .cons q cs ss, outer =>
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let seed : SourceRows :=
      { rows := [cells], width := cells.length, outer := cells, fault := .none }
    (cs.proposals ctx db initial result (some cells)).flatMap fun child =>
      let runs := cs.run ctx db initial child (some cells)
      let nodes : Proposals (NodeChoices q) := match h : q.compound with
        | some cmp => (cmp.nodeCandidates ctx q cells runs).map fun (b, ops) =>
          (b, by simpa only [h, Option.map_some, Option.getD_some] using ops)
        | none =>
          let source := q.joinOccurrences ctx db initial q.sources (cs.queries.zip runs) seed
          let blocks := match source with
            | some (.ok src) => q.proposalsOn ctx src.rows result
            | none | some (.error _) => .ofList [{}]
          blocks.map fun b => (b, CompoundChoices.sample _)
      nodes.flatMap fun node =>
        (ss.proposals ctx db initial result outer).map fun siblings => (node, child, siblings)

/-- Search for a certificate of a linked SELECT. The first check uses the sample.
Each further check validates a whole tree with {name}`LinkedRoot.check`. The limit
bounds the total number of checks across all occurrences. For example, a limit of
one checks only the sample. -/
def LinkedRoot.findCertificate {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (result : Ranked (List Value)) (limit : Nat) :
    SearchOutcome root.tree.Cert :=
  let candidates := Proposals.cons root.tree.sample fun _ =>
    root.tree.proposals ctx db initial result none
  candidates.search (fun c => root.check ctx db initial c result) limit

end Belay.Sqlite.Model.Resolved
