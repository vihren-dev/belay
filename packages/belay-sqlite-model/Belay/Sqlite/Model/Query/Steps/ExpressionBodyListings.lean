module

import Belay.Sqlite.Model.Forms.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Calm.SingleRanking
import Belay.Sqlite.Model.Query.Eval.NestedCompound
import Belay.Sqlite.Model.Query.Eval.NestedQuery
import Belay.Sqlite.Model.Query.Eval.NestedRun
import Belay.Sqlite.Model.Query.Eval.PossibleResults
import Belay.Sqlite.Model.Query.Eval.QueryWindow
import Belay.Sqlite.Model.Query.Eval.SubqueryContext
import Belay.Sqlite.Model.Query.Steps.BlockListable
import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Whether the budget can pay for every permutation of the given number of rows.
Divide the available units before each recursive call. For example, two rows need two units.
Use zero units to decline every enumeration. -/
def ordersFit (units : Nat) : Nat → Bool
  | 0 => units != 0
  | n + 1 => n + 1 ≤ units && ordersFit (units / (n + 1)) n

/-- Enumerate arrangements in group order. An empty ranking permits the empty list. -/
def groupOrders {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | g :: gs =>
    let tails := groupOrders gs
    (permutationsOf g).flatMap fun first => tails.map (first ++ ·)

/-- List the arrangements of a fixed body ranking at its supplied depths.
Charge for all permutations before generating any. Use zero fuel to decline. -/
def ExpressionBody.fixedInputs (b : ExpressionBody) (lower : List EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value)) (fuel : Nat) :
    Option (List (List (List Value))) := do
  let ctx :: tail := lower | none
  let [rank] ← b.tree.onlyRankings ctx db initial (some (key.getD [])) (some tail) | none
  let groups := List.map (Bag.sample rowOrder) rank
  guard (ordersFit fuel (groups.map List.length).sum)
  return groupOrders groups

/-- List the body arrangements after its bound window. A noncompound body can read fixed
child rankings from its supplied stack. Their sample must agree with the inputs to the
join. When its block passes the listing test, charge for the tie orders before cutting
each order with the window. An empty arrangement is a possible membership input. -/
def ExpressionBody.cutInputs (b : ExpressionBody) (lower : List EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value)) (fuel : Nat) :
    Option (List (List (List Value))) := do
  let ctx :: tail := lower | none
  let q := b.query
  guard (q.compound.isNone && !q.skipsDerived ctx)
  let cells := outerCells q.outer (key.getD [])
  let seed : SourceRows := ⟨[cells],cells.length,.none,cells⟩
  let rankings : Option (List (Ranked (List Value))) := match tail with
    | [] => some (b.children.queries.map fun _ => [])
    | next :: rest => b.children.onlyRankings next db initial (some cells) (some rest)
  let ranks ← rankings
  let uses := b.children.queries.zip (match tail with
    | [] => b.children.queries.map fun _ => some {}
    | next :: rest => b.children.run next db initial b.children.sample (some cells) (some rest))
  guard (uses.mapM (fun u => u.2.map fun r => r.groups.map Bag.ofList) == some ranks)
  let .ok src ← q.joinOccurrences ctx db initial q.sources uses seed | none
  let bound ← q.bindWindow ctx.parameters
  guard (q.listableOn ctx src.rows)
  let groups := bound.tieGroupRows ctx src.rows
  guard (ordersFit fuel (groups.map List.length).sum)
  return ((groupOrders groups).map (slice bound.offset bound.limit)).eraseDups

/-- List arrangements at one enclosing key within the supplied budget. First try a fixed
body ranking, including a compound. If a window can cut a tie in a listable block, try
all arrangements through that window. Use zero units to decline. -/
def ExpressionBody.inputArrangements (b : ExpressionBody) (lower : List EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value)) (fuel : Nat) :
    Option (List (List (List Value))) :=
  (b.fixedInputs lower db initial key fuel).orElse fun _ => b.cutInputs lower db initial key fuel

end Belay.Sqlite.Model.Resolved
