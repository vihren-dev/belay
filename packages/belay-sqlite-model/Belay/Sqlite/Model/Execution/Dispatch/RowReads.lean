module

public import Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
import Belay.Sqlite.Model.Catalog.Exec -- shake: keep

public section

set_option doc.verso true

/-! Classify resolved reads and construct pinned witnesses for point queries. -/

namespace Belay.Sqlite.Model

/-- Look up a shared table in the current request's scan frame. A saved
snapshot is never a live operand, even if its catalog matches. -/
def RowLocation.operand (loc : RowLocation) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) : Option (Nat × CatalogTable) := do
  let .live owner slot := loc.image | none
  guard (id == owner)
  let catalogs := h.session.state.database.map Database.catalog
  let (position, shape) ← (← catalogs.get slot).findTable loc.name
  let env := ReadEnvironment.forWrite catalogs plan.slot
  let index ← env.operand slot position
  guard (slot == plan.slot || env.inputs == plan.inputs)
  return (index, shape)

/-- Use ordinary parameter binding for a literal or bound point key.
An invalid index or non-integer value cannot select a probe. -/
def Resolved.Expr.pointConstant (params : List Value) (e : Resolved.Expr) : Option Int := do
  let value ← match e with
    | .literal v => some v
    | .parameter n => if n == 0 then none else some (parameterValue params n)
    | .column .. | .compare .. | .and .. | .or .. | .not .. | .isNull .. | .arithmetic ..
    | .cast .. | .coalesce .. | .json .. | .now .. | .counter .. | .date .. | .scalar ..
    | .exists .. | .inQuery .. | .subquery .. | .inList .. | .aggregateValue .. => none
  let .integer k := value | none
  return k

/-- Recognize integer point evidence on the extra hidden column. Retain
the signed key for comparison with the ordinary query evaluator. -/
def Resolved.Query.pointKey (query : Resolved.Query) (params : List Value)
    (width : Nat) : Option Int := do
  let some (.compare .eq (some .integer) left right _) := query.filter | none
  if left == .column width then right.pointConstant params else
    if right == .column width then left.pointConstant params else none

/-- Map a recognized signed key on the column at the given width to a
natural copy-assignment slot for probe counting. Negative keys use the absent slot zero because copy assignments
start at one. Use {name}`Resolved.Query.pointKey` for the original key. -/
def Resolved.Query.pointSlot (query : Resolved.Query) (params : List Value)
    (width : Nat) : Option Nat :=
  (query.pointKey params width).map Int.toNat

/-- For one base table and column projections, classify reads unaffected
by rowid assignment and those that need a single key. An absent outer
option requests fallback. An absent inner option needs no pin. -/
def RowGroup.readKey (g : RowGroup) (id : Int) (h : SqliteHandle)
    (plan : SchemaPlan) (params : List Value) : Option (Option Nat) := do
  let .query query [] := plan.statement | none
  let [source] := query.sources | none
  guard (source.condition.isNone && query.compound.isNone && query.distinct.isNone &&
    query.having.isNone && query.groupBy.isEmpty && query.offset == 0 &&
    query.limit.isNone && query.limitParameter.isNone && query.offsetParameter.isNone)
  let count := query.columns == [.aggregate .countRows] && query.orderBy.isEmpty
  let projection := !query.aggregate && query.columns.all (· matches .scalar (.column _))
  guard (count || projection)
  match source.source with
  | .table _ =>
    guard (query.filter.isNone && query.orderBy.all (fun term => term.key matches .output _ | .expression (.column _)))
    return none
  | .rowidTable pos =>
    let (_, shape) ← (g.locations.filterMap (·.operand id h plan)).find? (·.1 == pos)
    guard query.orderBy.isEmpty
    return some (← query.pointSlot params shape.columns.length)
  | .initialTable .. | .each .. | .subquery .. | .pragma .. => none

/-- Collect the distinct full replies at a key, stopping at the first new
reply beyond the remaining budget. Equal occurrences stay in the assignment.
The accumulator stores earlier replies in reverse arrival order. -/
def RowGroup.collectReplies {α : Type} [DecidableEq α] :
    List α → List α → Nat → Option (List α)
  | [], seen, _ => some seen.reverse
  | answer :: rest, seen, left =>
    if answer ∈ seen then collectReplies rest seen left
    else match left with
    | 0 => none
    | n + 1 => collectReplies rest (answer :: seen) n

/-- Pin a complete payload at a key in every image. Absence preserves
the group because all its realizations have the same domain. -/
def RowGroup.probe (g : RowGroup) (s : SqliteSystem) (k : Nat)
    (answer : Option (List Value)) : Option (SqliteSystem × RowGroup) := do
  let some payload := answer | return (s, g)
  let pinned ← g.assignment.pin k payload
  let next ← (g.patchTo pinned).rebuild s
  return (next, { g with assignment := pinned })

/-- Return the submitted payload count and probed witness pairs. Keep the
count if a stale image prevents witness replacement.
For example, refusal before expansion costs zero probes. Use a zero
budget to disallow expansion. -/
def RowGroup.countProbes (g : RowGroup) (s : SqliteSystem) (k budget : Nat) :
    Nat × Option (List (SqliteSystem × RowGroup)) :=
  match collectReplies (g.assignment.answers k) [] budget with
  | none => (0, none)
  | some choices => (choices.length, choices.mapM (g.probe s k))

/-- Obtain one witness per distinct full payload, including one for an
absent key. The caller budgets the expansion before extracting systems.
A stale image causes a refusal rather than losing just that alternative. -/
def RowGroup.probes (g : RowGroup) (s : SqliteSystem) (k budget : Nat) :
    Option (List (SqliteSystem × RowGroup)) :=
  (g.countProbes s k budget).2

end Belay.Sqlite.Model
