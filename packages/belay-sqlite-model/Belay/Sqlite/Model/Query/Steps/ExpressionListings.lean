module

public import Belay.Sqlite.Model.Query.RowOrder
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import BelaySqliteDomain.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Calm.NestedReadiness
import Belay.Sqlite.Model.Query.Calm.OperandReadiness
import Belay.Sqlite.Model.Query.Eval.NestedExecution
import Belay.Sqlite.Model.Query.Eval.NestedQuery
import Belay.Sqlite.Model.Query.Eval.PossibleSources
import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import Belay.Sqlite.Model.Query.Eval.QueryOperations
import Belay.Sqlite.Model.Query.Steps.BlockCertainty
import Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! Validate the table of choices for all expression reads before accepting a ranking. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- The pick is absent exactly when {name}`Ranked.canon` has no groups. Otherwise the
chosen row belongs to its first nonempty group. -/
def scalarPickValid {α : Type} [DecidableEq α] (groups : List (List α)) (pick : Option α) : Prop :=
  match (Ranked.canon (groups.map Bag.ofList)).head?, pick with
  | none, none => True
  | some g, some row => row ∈ g
  | _, _ => False

/-- Decide scalar membership on the canonical first group, including an empty ranking. -/
@[no_expose] instance instDecidableScalarPick {α : Type} [DecidableEq α] (groups : List (List α))
    (pick : Option α) : Decidable (scalarPickValid groups pick) := by
  unfold scalarPickValid
  split <;> try infer_instance
  rename_i g row _
  exact Quotient.recOnSubsingleton g fun l => inferInstanceAs (Decidable (row ∈ l))

/-- A scalar chooses a member of the first nonempty group. If the run has no rows or
is unavailable, the pick must be absent. Other readers accept every result. -/
def ExpressionReader.ValidPick : (r : ExpressionReader) → r.Pick → Option NestedResult → Prop
  | .scalar, p, some r => scalarPickValid r.groups p
  | .scalar, none, none => True
  | .scalar, some _, none => False
  | .existence, _, _ | .membership, _, _ => True

/-- Decide the pick requirement by inspecting the reader and the result. -/
@[no_expose] instance ExpressionReader.instDecidableValidPick (k : ExpressionReader) (p : k.Pick)
    (r : Option NestedResult) : Decidable (k.ValidPick p r) := by
  cases k <;> cases r <;> cases p <;> simp only [ExpressionReader.ValidPick] <;> infer_instance

/-- The index and normalized enclosing cells identify an explicit choice in this statement. -/
def ExpressionEntry.key {q : Query} {root : ExpressionRoot q} (e : ExpressionEntry root) :
    Nat × Option (List Value) := (root.expansion.bodies[e.body].index, e.cells)

/-- An entry is valid on the supplied database and context when all three conditions hold.

* Its cells match the normalized key of its descriptor.
* If the body has a result, its structural choices pass. A missing result requires nothing here.
* For a scalar entry, {name}`scalarPickValid` checks the result groups, including on failure.
  An unavailable result requires an absent pick. Other readers require no pick. -/
def ExpressionEntry.Valid {q : Query} {root : ExpressionRoot q} (e : ExpressionEntry root)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (table : ExpressionTable root) : Prop :=
  let b := root.expansion.bodies[e.body]
  let r := b.run (root.levels base db initial table b.height) db initial e.cells e.inner
  e.cells = b.cells (e.cells.getD []) ∧ r.all (·.valid) = true ∧ b.reader.ValidPick e.pick r

/-- The entry check evaluates its key width, structural choices and scalar membership. -/
@[no_expose] instance ExpressionEntry.instDecidableValid {q : Query} {root : ExpressionRoot q}
    (e : ExpressionEntry root) (base : EvalContext)
    (db : Database) (initial : Option Database) (table : ExpressionTable root) :
    Decidable (e.Valid base db initial table) := by unfold ExpressionEntry.Valid; infer_instance

/-- All supplied keys are distinct. Every supplied entry, including unused entries, has a
valid certificate and pick for its key. A missing key requires nothing. -/
def ExpressionTable.Valid {q : Query} {root : ExpressionRoot q} (table : ExpressionTable root)
    (base : EvalContext) (db : Database) (initial : Option Database) : Prop :=
  (table.map ExpressionEntry.key).Nodup ∧ ∀ e ∈ table, e.Valid base db initial table

/-- Decide validity by checking the finite list of keys and entries. -/
@[no_expose] instance ExpressionTable.instDecidableValid {q : Query} {root : ExpressionRoot q}
    (table : ExpressionTable root) (base : EvalContext)
    (db : Database) (initial : Option Database) : Decidable (table.Valid base db initial) := by
  unfold ExpressionTable.Valid
  infer_instance

/-- Check the finite expression table. The empty table selects only sample choices. -/
def ExpressionTable.valid {q : Query} {root : ExpressionRoot q} (table : ExpressionTable root)
    (base : EvalContext) (db : Database) (initial : Option Database) : Bool :=
  decide (table.Valid base db initial)

/-- A statement certificate is valid if its shared table is valid and every available root
result has valid structural choices. A missing root result imposes only the table check. -/
def ExpressionRoot.Valid {q : Query} (root : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) : Prop :=
  c.2.Valid base db initial ∧ (root.run base db initial c).all (·.valid) = true

/-- Decide both checks on the supplied certificate. -/
@[no_expose] instance ExpressionRoot.instDecidableValid {q : Query} (root : ExpressionRoot q)
    (base : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) :
    Decidable (root.Valid base db initial c) := by unfold ExpressionRoot.Valid; infer_instance

/-- Check the table and the structural choices of one statement certificate. Accept a
successful ranking when its canonical form equals that of the requested ranking.
Use {name}`ExpressionRoot.sample` to check the default choices. -/
def ExpressionRoot.check {q : Query} (root : ExpressionRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) (wanted : Ranked (List Value)) :
    Bool :=
  c.2.valid ctx db initial && (root.run ctx db initial c).any fun r =>
    r.valid && r.hasRanking && r.ending == .done &&
      Ranked.canon (r.groups.map Bag.ofList) == wanted.canon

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
