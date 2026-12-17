module

import Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import Belay.Sqlite.Model.Query.Eval.BlockCertificate
import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import Belay.Sqlite.Model.Query.Eval.NestedCompound
import Belay.Sqlite.Model.Query.Eval.NestedQuery
import Belay.Sqlite.Model.Query.Eval.NestedRun
import Belay.Sqlite.Model.Query.Eval.PossibleResults
import Belay.Sqlite.Model.Query.Eval.QueryEval
import Belay.Sqlite.Model.Query.Eval.QueryWindow
import Belay.Sqlite.Model.Query.Eval.SubqueryContext
import Belay.Sqlite.Model.Query.Steps.ExpressionBodyListings
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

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

/-- The budget per item after charging for all items and each projected row's columns and
sort terms. A count of zero uses the charge for one item. Use the distinct key count for
body choices and the scan length for outer assignments. -/
def Query.projectionUnits (q : Query) (count fuel : Nat) : Nat :=
  fuel / ((1 + q.columns.length + q.orderBy.length) * max 1 count)

/-- The remaining assignment budget for a bound outer window on a scan of the given size.
A window that can cut a group reserves one alternative per subset of the scan rows.
A full or empty window, or a scan with at most one row, uses ordinary projection units. -/
def Query.windowUnits (bound : Query) (n fuel : Nat) : Nat :=
  let units := bound.projectionUnits n fuel
  let whole := bound.offset == 0 && n ≤ bound.limit.getD n
  let cut := n > 1 && bound.offset < n && bound.limit != some 0 && !whole
  if cut then units >>> n else units

/-- List a plain projection or filter on the seed or one unconditional table scan. Each
distinct enclosing key chooses one arrangement of its body result. Repeated keys
share that choice. Charge for the scan before the join, and for each outer row in each
assignment. For a window that can cut the scan, reserve one result per subset. Without
enough units for the whole product, return no list. -/
def ExpressionRoot.keyListings {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat) :
    Option (List (Ranked (List Value))) := do
  let [b] := p.expansion.bodies | none
  guard ((b.reader == .scalar || b.reader == .membership && b.lowest.isSome) &&
    b.height < p.subs.length && p.expansion.children == .nil &&
    q.compound.isNone && !q.aggregate && q.distinct.isNone && p.totalReads base db initial)
  let bound ← q.bindWindow base.parameters
  let (n, width) ← q.scanSize db initial
  guard (n * (width + 1) ≤ fuel)
  let .ok src ← q.joinOccurrences base db initial q.sources [] ⟨[[]],0,.none,[]⟩ | none
  let keys := (src.rows.map b.cells).eraseDups
  let lower := p.levels base db initial [] b.height
  let sample := p.read [] db initial lower
  let part := q.projectionUnits keys.length fuel
  let fs ← choicesAt (fun k => (sample b.index (k.getD [])).rows)
    (fun k => b.inputArrangements lower db initial k part) keys (bound.windowUnits n fuel)
  let results := (fs.flatMap fun g =>
    bound.possibleResults { base with subqueries := keyedInput b g } src.rows).eraseDups
  return results

/-- List all canonical rankings of an admitted root within the budget.
A scalar can read an independent concatenation on the seed. A scalar on one scan can
choose an arrangement of a fixed ranking or a listable window at each enclosing key.
A correlated membership read uses the cells of the selected arrangement.
A successful empty query result is one ranking with no rows. -/
def ExpressionRoot.listings {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat) :
    Option (List (Ranked (List Value))) :=
  let choices := (p.concatListings base db initial fuel).orElse fun _ =>
    p.keyListings base db initial fuel
  choices.filter (!·.isEmpty)

end Belay.Sqlite.Model.Resolved
