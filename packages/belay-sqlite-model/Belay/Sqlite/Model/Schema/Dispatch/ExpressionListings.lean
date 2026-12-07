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
def ExpressionRoot.listings {q : Query} (p : ExpressionRoot q) (base : EvalContext)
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
  if results.isEmpty then none else return results

end Belay.Sqlite.Model.Resolved
