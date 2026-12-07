import Belay.Sqlite.Model.Schema.Dispatch.ExpressionReadiness
import Belay.Sqlite.Model.Bags.ForallArrange
import Belay.Sqlite.Model.Queries.Evaluation.PossibleResults

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Whether the budget can pay for every permutation of the given number of rows.
Divide the available units before each recursive call. For example, two rows need two units.
Use zero units to decline every enumeration. -/
def ordersFit (units : Nat) : Nat → Bool
  | 0 => units != 0
  | n + 1 => n + 1 ≤ units && ordersFit (units / (n + 1)) n

/-- The maximum number of rows and cells per row for one scan from the seed.
An absent source uses one empty row. A current or initial table uses its stored size.
Other sources give no bound here. -/
def Query.scanSize (q : Query) (db : Database) (initial : Option Database) :
    Option (Nat × Nat) :=
  let size := fun (t : Table) => (t.rows.length, t.shape.columns.length)
  match q.sources with
  | [] => some (1, 0)
  | [⟨.inner, .table i, none⟩] => (db.table i).map size
  | [⟨.inner, .initialTable i, none⟩] => (initial.bind (·.table i)).map size
  | _ => none

/-- List the body rows for one projected concatenation. Count all scan orders before
joining or filtering. Charge each order for its rows, cells and the caller's result.
For example, two input rows can give two different strings. A missing list leaves the
body to the sample evaluator. -/
def Query.concatInputs (q : Query) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (cells : List Value) (fuel resultCost : Nat) :
    Option (List (List (List Value))) := do
  let [.aggregate (.groupConcat e sep)] := q.columns | none
  guard (q.compound.isNone && q.aggregate && q.groupBy.isEmpty && q.having.isNone &&
    q.orderBy.isEmpty && q.aggregates.isEmpty && q.distinct.isNone)
  let bound ← q.bindWindow ctx.parameters
  guard (bound.offset == 0 && bound.limit.isNone)
  let (n, width) ← q.scanSize db initial
  guard (ordersFit (fuel / (1 + resultCost + (n + 1) * (1 + cells.length + width))) n)
  let seed : SourceRows := ⟨[cells], cells.length, .none, cells⟩
  let .ok src ← q.joinOccurrences ctx db initial q.sources [] seed | none
  let call := Aggregate.groupConcat e sep
  return ((permutationsOf (filtered ctx q src.rows)).map fun order =>
    [[call.eval ctx order]]).eraseDups

/-- Supply the rows of one independent descriptor at its index. Every other index
has the empty input. For example, an empty body supplies no rows at any index. -/
def independentInput (index : Nat) (rows : List (List Value)) (i : Nat)
    (_ : List Value) : SubqueryRun :=
  { rows := if i = index then rows else [], fault := .none }

/-- The work available to an expression listing in statement dispatch. A caller of
the lister can supply a smaller budget to limit the number of generated choices and cells. -/
def expressionListingBudget : Nat := 4096

/-- List the canonical results of a plain projection or filter on the one-row seed.
Its single independent body can project an unordered concatenation. Use zero fuel to
decline a listing. A successful empty query result is one ranking with no rows. -/
def ExpressionRoot.concatListings {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat) :
    Option (List (Ranked (List Value))) := do
  let [b] := p.expansion.bodies | none
  guard (p.subs.length == 1 && b.height == 0 && b.lowest.isNone && b.children == .nil &&
    p.expansion.children == .nil && q.sources.isEmpty && q.compound.isNone &&
    !q.aggregate && q.distinct.isNone)
  let bound ← q.bindWindow base.parameters
  let zero := subqueryContext base.clock base.counters base.parameters db p.subs initial 0
  let inputs ← b.query.concatInputs zero db initial (outerCells b.query.outer []) fuel
    (1 + q.columns.length + q.orderBy.length)
  let results := (inputs.flatMap fun rows =>
    bound.possibleResults { base with subqueries := independentInput b.index rows } [[]]).eraseDups
  return results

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

/-- Enumerate one value per key, using the fallback elsewhere. Divide the budget by each
number of choices before constructing any part of the product. Empty choices or zero units
decline the listing. -/
def choicesAt {κ α : Type} [DecidableEq κ] (fallback : κ → α) (options : κ → Option (List α)) :
    List κ → Nat → Option (List (κ → α))
  | [], fuel => if fuel = 0 then none else some [fallback]
  | k :: ks, fuel => do
    let vs ← options k
    guard (!vs.isEmpty && vs.length ≤ fuel)
    let rest ← choicesAt fallback options ks (fuel / vs.length)
    return vs.flatMap fun value => rest.map fun f key => if key = k then value else f key

/-- Answer the descriptor from its normalized key. Other indices have empty inputs. -/
def keyedInput (b : ExpressionBody) (g : Option (List Value) → List (List Value))
    (i : Nat) (row : List Value) : SubqueryRun :=
  {rows := if i = b.index then g (b.cells row) else [], fault := .none}

/-- List a plain projection or filter on the seed or one unconditional table scan. Each
distinct enclosing key chooses one arrangement of its fixed body ranking. Repeated keys
share that choice. Charge for the scan before the join, and for each outer row in each
assignment. For a window that can cut the scan, reserve one result per subset. Without
enough units for the whole product, return no list. -/
def ExpressionRoot.keyListings {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat) :
    Option (List (Ranked (List Value))) := do
  let [b] := p.expansion.bodies | none
  guard (b.reader == .scalar && b.height < p.subs.length && p.expansion.children == .nil &&
    q.compound.isNone && !q.aggregate && q.distinct.isNone && p.totalReads base db initial)
  let bound ← q.bindWindow base.parameters
  let (n, width) ← q.scanSize db initial
  guard (n * (width + 1) ≤ fuel)
  let .ok src ← q.joinOccurrences base db initial q.sources [] ⟨[[]],0,.none,[]⟩ | none
  let keys := (src.rows.map b.cells).eraseDups
  let lower := p.levels base db initial [] b.height
  let sample := p.read [] db initial lower
  let cost := 1 + q.columns.length + q.orderBy.length
  let part := fuel / (cost * max 1 keys.length)
  let units := fuel / cost / max 1 n
  let whole := bound.offset == 0 && n ≤ bound.limit.getD n
  let cut := n > 1 && bound.offset < n && bound.limit != some 0 && !whole
  let units := if cut then units >>> n else units
  let fs ← choicesAt (fun k => (sample b.index (k.getD [])).rows)
    (fun k => b.fixedInputs lower db initial k part) keys units
  let results := (fs.flatMap fun g =>
    bound.possibleResults { base with subqueries := keyedInput b g } src.rows).eraseDups
  return results

/-- List all canonical rankings of an admitted root within the budget.
A scalar can read an independent concatenation on the seed. A scalar on one scan can
choose an arrangement of a fixed ranking at each enclosing key.
A successful empty query result is one ranking with no rows. -/
def ExpressionRoot.listings {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat) :
    Option (List (Ranked (List Value))) :=
  let choices := (p.concatListings base db initial fuel).orElse fun _ =>
    p.keyListings base db initial fuel
  choices.filter (!·.isEmpty)

end Belay.Sqlite.Model.Resolved
