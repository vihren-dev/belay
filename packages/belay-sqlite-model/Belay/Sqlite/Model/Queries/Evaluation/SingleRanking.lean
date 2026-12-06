import Belay.Sqlite.Model.Queries.Evaluation.NestedCheck
import Belay.Sqlite.Model.Queries.Steps.BlockListable

set_option doc.verso true

/-! Test whether each reached block gives one ranking. -/

namespace Belay.Sqlite.Model
open Bags

/-- Select the whole tie groups inside a window. A cut through a group gives no answer.
For example, a zero limit gives the empty ranking for every offset. -/
def Bags.Ranked.wholeWindow {α : Type} (skip : Nat) (keep : Option Nat) :
    Ranked α → Option (Ranked α)
  | [] => some []
  | g :: gs =>
    if g.card ≤ skip then wholeWindow (skip - g.card) keep gs
    else match keep with
    | some 0 => some []
    | none => if skip = 0 then some (g :: gs) else none
    | some (n + 1) =>
      if skip = 0 ∧ g.card ≤ n + 1 then
        (g :: ·) <$> wholeWindow 0 (some (n + 1 - g.card)) gs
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
        Ranked.wholeWindow bound.offset bound.limit
          ((bound.tieGroupRows ctx src.rows).map Bag.ofList)
      else none

/-- Return the fixed ranking of each sibling in order when its block passes the certainty
tests. A bound zero limit skips the derived sources. Otherwise each child must have a fixed
ranking before the parent tests its joined rows. Compounds give no answer. Use an absent
outer row for a root. -/
def Occurrences.onlyRankings (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → Option (List (Ranked (List Value)))
  | .nil, _ => some []
  | .cons q cs ss, outer =>
    if q.compound.isSome then none else do
      let cells := outer.elim [] fun row =>
        row.take q.outer ++ List.replicate (q.outer - row.length) .null
      let seed : SourceRows :=
        { rows := [cells], width := cells.length, outer := cells, fault := .none }
      let uses := cs.queries.zip (cs.run ctx db initial cs.sample (some cells))
      let head ← q.onlyBlockRanking ctx db initial seed uses
        (fun _ => cs.onlyRankings ctx db initial (some cells))
      return head :: (← ss.onlyRankings ctx db initial outer)

/-- Return the unique ranking established by the block tests. For example, an outer zero
limit forgets a child's uncertain cut. For a single-state query, use an absent initial
database. -/
def LinkedRoot.onlyRanking {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) : Option (Ranked (List Value)) := do
  let [r] ← root.tree.onlyRankings ctx db initial none | none
  return r

end Resolved
end Belay.Sqlite.Model
