module

public import Belay.Sqlite.Model.Certificates.Certainty
import Belay.Sqlite.Model.Query.Eval.BlockCertificate
import Belay.Sqlite.Model.Query.Eval.CompoundChoices
import Belay.Sqlite.Model.Query.Eval.CompoundRows
import Belay.Sqlite.Model.Query.Eval.NestedRun
import Belay.Sqlite.Model.Query.Eval.PossibleResults
import Belay.Sqlite.Model.Query.Eval.QueryResults
import Belay.Sqlite.Model.Query.Eval.QueryWindow
import Belay.Sqlite.Model.Query.Steps.BlockListable
import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Test whether each reached block gives one ranking. -/

namespace Belay.Sqlite.Model
open Bags

/-- Test whether all cuts through a tie group select identical values. If the test
passes, return the tie groups of the sample window. A zero limit returns no groups. -/
def Bags.Ranked.certainWindow {α : Type} [BEq α] (skip : Nat) (keep : Option Nat)
    (gs : List (List α)) : Option (Ranked α) :=
  if Certificates.windowCertain skip keep gs then some ((windowLists skip keep gs).map Bag.ofList)
  else none

namespace Resolved

/-- Test the block on its joined source rows. Each supplied child must have the ranking
used for the join. A skipped source needs no child ranking. -/
def Query.onlyBlockRanking (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (seed : SourceRows) (uses : List (Query × Option NestedResult))
    (children : Unit → Option (List (Ranked (List Value)))) : Option (Ranked (List Value)) :=
  if q.skipsDerived ctx then some [] else do
    let ranks ← children ()
    if uses.mapM (fun u => u.2.map fun r => r.groups.map Bag.ofList) != some ranks then none
    else
      let .ok src ← q.joinOccurrences ctx db initial q.sources uses seed | none
      let bound ← q.bindWindow ctx.parameters
      if bound.listableOn ctx src.rows then
        Ranked.certainWindow bound.offset bound.limit
          (bound.tieGroupRows ctx src.rows)
      else none

/-- Test the representatives in the input-order fold. Return its rows when every
operator has certain representatives. Use the accumulated left rows at each operator. -/
def certainCompoundRows {β : Type} (cols : List Collation) (read : β → List (List Value))
    (terms : List (CompoundOperator × β)) (left : List (List Value)) : Option (List (List Value)) :=
  let (rows, certain) := combinedRows cols read (fun op l r _ => op.keepsCertain cols l r)
    terms (CompoundChoices.sample _) (left, true)
  if certain then some rows else none

/-- Combine fixed operand bags and test the window on the fresh compound records. -/
def Compound.onlyRanking (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (ranks : List (Ranked (List Value))) : Option (Ranked (List Value)) := do
  let bound ← q.bindWindow ctx.parameters
  guard (ranks.length == cmp.rest.length + 1)
  let read := fun (i : Nat) => (ranks[i]?.getD []).toBag.sample rowOrder
  let rows ← certainCompoundRows cmp.collations read
    (numberTerms (compoundOperators cmp.rest) 1).val (read 0)
  let records := rows.map (q.compoundRecord ctx outer)
  return Ranked.map Prod.fst (← Ranked.certainWindow bound.offset bound.limit
    (Ranked.rankLists bound.recordOrder records))

/-- Return the fixed ranking of each sibling in order when its block passes the certainty
tests. A bound zero limit skips the derived sources. Otherwise each child must have a fixed
ranking before the parent tests its joined rows or combines its operands. Use an absent
outer row for a root. A supplied stack selects the context at each structural depth.
An exhausted stack supplies empty child rankings. -/
def Occurrences.onlyRankings (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → (below : Option (List EvalContext) := none) →
      Option (List (Ranked (List Value)))
  | .nil, _, _ => some []
  | .cons q cs ss, outer, below => do
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let seed : SourceRows := ⟨[cells],cells.length,.none,cells⟩
    let next := below.bind List.head?
    let uses := cs.queries.zip (match below with
      | some [] => cs.queries.map fun _ => some {}
      | _ => cs.run (next.getD ctx) db initial cs.sample (some cells) (below.map List.tail))
    let children := fun _ : Unit => match below with
      | some [] => some (cs.queries.map fun _ => [])
      | _ => cs.onlyRankings (next.getD ctx) db initial (some cells) (below.map List.tail)
    let head ← match q.compound with
      | some cmp => do cmp.onlyRanking ctx q cells (← children ())
      | none => q.onlyBlockRanking ctx db initial seed uses children
    return head :: (← ss.onlyRankings ctx db initial outer below)

/-- Return the unique ranking established by the block tests. For example, an outer zero
limit forgets a child's uncertain cut. For a single-state query, use an absent initial
database. -/
def LinkedRoot.onlyRanking {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) : Option (Ranked (List Value)) := do
  let [r] ← root.tree.onlyRankings ctx db initial none | none
  return r

end Resolved
end Belay.Sqlite.Model
