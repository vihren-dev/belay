import BelaySqlite.Decision
import BelayRelational.Finite

set_option doc.verso true

/-! Two typed reads on tables of signed SQLite integers and NULLs. A client
supplies the live occurrences in table order. For the aggregate, select a scan
or a covering index. For the inner join, choose the driving table. These
contracts describe the algorithms separately from the SQL resolver. -/

namespace BelaySqlite.Traversal
open Belay.Relational BelayFoundations.Exec

/-- An integer cell, with {lean}`(none : Option Int)` for SQL NULL. -/
abbrev Cell := Option Int

/-- A table occurrence. The join uses only the first two columns. -/
structure Entry where
  /-- Grouping key or join operand. -/
  key : Cell
  /-- Argument to the numeric operations. -/
  value : Cell
  /-- Bare column from this occurrence. Omit it on a two-column table. -/
  tag : Cell := none
  deriving Repr, DecidableEq

/-- The arithmetic error in the typed reads. An execution that reaches it
has a definite SQL failure. -/
inductive Failure where
  /-- SQLite cannot represent the magnitude of the minimum signed integer. -/
  | overflow
  deriving Repr, DecidableEq

/-- Return one hidden binary choice at the caller's address. The two
branches share the decision for the entire statement. -/
def alternatives {α : Type} (site : Decision) (read : Bool → α) : Program Ops α :=
  .ask (.choose { site with last := 1 }) fun i => .ret (read (i.val == 1))

/-- The sole argument on which integer ABS fails. -/
def dangerous (v : Cell) := v == some (-9223372036854775808)

/-- Test the right-only conjunct ABS(v) before producing any matching rows.
Both zero and NULL reject the row. -/
private def residual (r : Entry) : Except Failure Bool :=
  if dangerous r.value then .error .overflow else .ok (r.value.getD 0 != 0)

/-- Match equal present keys. Null keys do not join. -/
private def keyMatch (l r : Entry) := l.key.isSome && l.key == r.key

/-- Project the two payloads under equality of keys and ABS of the right
payload. A right-driven plan tests ABS before probing the left side. The
left-driven plan tests ABS on matching right rows only. -/
def inner (left right : List Entry) (rightFirst : Bool) :
    Except Failure (List (Cell × Cell)) := do
  if rightFirst then
    let rows ← right.filterM residual
    return rows.flatMap fun r => ((left.filter (keyMatch · r)).map fun l => (l.value, r.value))
  let blocks ← left.mapM fun l => do
    let rows ← (right.filter (keyMatch l)).filterM residual
    pure (rows.map fun r => (l.value, r.value))
  return blocks.flatten

/-- One aggregate identity. Qualified and unqualified references to v
resolve to the same call. -/
inductive Call where
  /-- COUNT of all occurrences. -/
  | count
  /-- COUNT of non-NULL payloads. -/
  | nonnull
  /-- MIN of the payload. -/
  | min
  /-- MAX of the payload. -/
  | max
  /-- MAX of unary plus on the payload. This is a separate occurrence
  for aggregate discovery. -/
  | plusMax
  /-- MAX of the absolute value of the payload. -/
  | absMax
  deriving Repr, DecidableEq

/-- A typed aggregate page. Choose the visible columns in projection
order. Use the defaults for all groups in ascending key order. -/
structure Query where
  /-- First projected aggregate. -/
  first : Call
  /-- Additional projected aggregates, including repetitions. -/
  rest : List Call := []
  /-- Optional additional ascending sort key before the group key. -/
  order : Option Call := none
  /-- A group must meet this inclusive threshold. NULL fails the test. -/
  having : Option (Call × Int) := none
  /-- Set to false for one global result, even on empty input. -/
  grouped : Bool := true
  /-- Maximum number of qualifying groups to emit. -/
  limit : Nat := 9223372036854775807
  /-- Number of qualifying groups to skip. -/
  offset : Nat := 0

/-- Discover calls in projection order, followed by ordering and HAVING. -/
def Query.calls (q : Query) :=
  q.first :: (q.rest ++ q.order.toList ++ (q.having.map Prod.fst).toList)

/-- Ascending numeric order places NULL before integers. -/
def asc : Cell → Cell → Bool
  | none, _ => true
  | some _, none => false
  | some x, some y => x ≤ y

/-- Scan in the supplied table order or visit the covering index on k,
descending v and descending tag. Preserve all duplicate occurrences. -/
def access (rows : List Entry) (indexed : Bool) : List Entry :=
  if indexed then rows.mergeSort fun x y =>
    if x.key != y.key then asc x.key y.key
    else if x.value != y.value then asc y.value x.value
    else asc y.tag x.tag
  else rows

/-- Ascending group names. A global group uses a placeholder NULL key. -/
def keys (q : Query) (rows : List Entry) : List Cell :=
  if q.grouped then ((rows.map Entry.key).mergeSort asc).eraseDups else [none]

/-- Restrict occurrences before projecting a column, retaining their order. -/
def members (q : Query) (rows : List Entry) (key : Cell) :=
  ((Family.ofList rows).select fun r => !q.grouped || r.key == key).rows

/-- Canonical group payloads preserve multiplicity and NULLs. Use them
for arithmetic only. Preserve the traversal separately for bare columns. -/
def payloads (q : Query) (rows : List Entry) (key : Cell) :=
  ((members q rows key).map Entry.value).mergeSort asc

/-- Arithmetic on a group after the ABS error check. -/
private def value (vs : List Cell) (c : Call) : Cell :=
  let ns := vs.filterMap id
  match c with
  | .count => some vs.length
  | .nonnull => some ns.length
  | .min => ns.min?
  | .max | .plusMax => ns.max?
  | .absMax => (ns.map fun n => (n.natAbs : Int)).max?

/-- A qualifying group before looking up its representative. -/
structure Summary where
  /-- The grouping key, or NULL for global aggregation. -/
  key : Cell
  /-- The requested aggregates, without hidden calls. -/
  values : List Cell
  /-- First sorting component when ordering by an aggregate. -/
  rank : Cell
  deriving Repr, DecidableEq

/-- Compute a demanded group. A hidden call can fail even in a rejected
group. Arithmetic failure takes priority over HAVING. -/
def summarize (q : Query) (k : Cell) (vs : List Cell) : Except Failure (Option Summary) :=
  if q.calls.contains .absMax && vs.any dangerous then .error .overflow
  else
    let keep := match q.having with
      | none => true
      | some (c, bound) => (value vs c).any (fun n => decide (bound ≤ n))
    if keep then .ok (some ⟨k, (q.first :: q.rest).map (value vs), q.order.bind (value vs)⟩)
    else .ok none

/-- Visit keys until enough groups pass HAVING. A rejected group consumes
no page position. -/
private def collect (q : Query) (cells : Cell → List Cell) :
    Nat → List Cell → Except Failure (List Summary)
  | 0, _ | _, [] => .ok []
  | n+1, k :: ks => do
    match ← summarize q k (cells k) with
    | none => collect q cells (n+1) ks
    | some row => return row :: (← collect q cells n ks)

/-- Demand the offset and one page in key order. Ordering by an aggregate
requires all groups. LIMIT zero suppresses all arithmetic. -/
def page (q : Query) (rows : List Entry) : Except Failure (List Summary) := do
  if q.limit == 0 then return []
  let ks := keys q rows
  let bound := if q.order.isSome then ks.length else q.offset + q.limit
  let kept ← collect q (payloads q rows) bound ks
  let sorted := if q.order.isSome then kept.mergeSort (fun a b => asc a.rank b.rank) else kept
  return (sorted.drop q.offset).take q.limit

/-- The last distinct extremum in discovery order controls the bare
columns. Without an extremum the first row supplies them. -/
def deciding (q : Query) :=
  (q.calls.eraseDups.filter (fun c => c != .count && c != .nonnull)).getLast?

/-- Higher scores win. Mathematical negation for MIN cannot overflow. -/
private def score (c : Option Call) (r : Entry) : Cell :=
  match c with
  | none => some 0
  | some .min => r.value.map (- ·)
  | some .absMax => r.value.map (fun n => (n.natAbs : Int))
  | some .max | some .plusMax | some .count | some .nonnull => r.value

/-- Keep the earliest maximum score, or the last row when all scores
are NULL. Choose one entire occurrence for all bare fields. -/
def choose (c : Option Call) (x y : Entry) : Entry :=
  if (score c x).isNone || !asc (score c y) (score c x) then y else x

/-- A group without input rows has no representative. -/
def representative (q : Query) (rows : List Entry) (k : Cell) : Option Entry :=
  match members q rows k with
  | [] => none
  | r :: rs => some (rs.foldl (choose (deciding q)) r)

/-- A bare-column extension of a common aggregate result. Both extra
columns come from the same optional occurrence. -/
structure Output where
  /-- Result shared with the aggregate-only read. -/
  summary : Summary
  /-- The selected source, absent on empty global input. -/
  source : Option Entry
  deriving Repr, DecidableEq

/-- Attach representatives only to emitted groups. Preserve any error
from projected, HAVING or ordering expressions. -/
def execute (q : Query) (rows : List Entry) (indexed : Bool) : Except Failure (List Output) :=
  let xs := access rows indexed
  (page q xs).map fun groups => groups.map fun g => ⟨g, representative q xs g.key⟩

/-- Emit the common aggregate columns. Enable the extension for bare k
and tag, including the global case where the key can also vary. -/
def Output.columns (bare : Bool) (out : Output) : List Cell :=
  if bare then out.source.bind Entry.key :: out.source.bind Entry.tag :: out.summary.values
  else out.summary.values

/-- Omit the tag and any global bare key. In grouped mode the caller can
keep the key from the selected occurrence. Errors remain observable. -/
def projected (q : Query) (keepKey : Bool) (rows : List Entry) (indexed : Bool) :
    Except Failure (List (List Cell)) :=
  (execute q rows indexed).map fun outputs => outputs.map fun out =>
    if q.grouped && keepKey then out.source.bind Entry.key :: out.summary.values
    else out.summary.values

end BelaySqlite.Traversal
