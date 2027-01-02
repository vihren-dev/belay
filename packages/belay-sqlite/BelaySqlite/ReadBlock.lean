import BelaySqlite.Execution
import BelaySqlite.ReadDelivery
import BelaySqlite.ReadPage

set_option doc.verso true

/-! Give aggregate readers, DISTINCT and pagination disjoint ranges of
hidden decisions. The program binds each answer before constructing the
input for the next operator. -/

namespace BelaySqlite.Read
open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved BelayFoundations.Exec

/-- A statement occurrence owns a range of sites. Move past the positions
used to permute the previous input, even when some answers were forced. -/
def advance (key : Decision) (n : Nat) : Decision :=
  { key with site := key.site + n }

/-- Make independent choices for the named readers. For example, two
different result columns can read different members of one group. -/
def readers {α β : Type} (width : Nat) (choose : Decision → α → Program Ops β) :
    Decision → List α → Program Ops (List (α × β))
  | _, [] => .ret []
  | key, x :: xs =>
    (choose key x).bind fun y =>
      (readers width choose (advance key width) xs).bind fun rest => .ret ((x, y) :: rest)

/-- Supply a traversal for each expression aggregate, indexed by call,
and each direct aggregate column, indexed by position. MIN and MAX can
return any tied extremum by visiting it first. A scalar reader can keep
the deciding row (zero) or read any particular group member. -/
def groupChoices (key : Decision) (q : Query) (g : GroupRows) : Program Ops GroupCertificate :=
  let cols := q.columns.zipIdx
  let calls := q.groupCalls
  let aggregates := cols.filterMap fun
    | (.aggregate _, n) => some n
    | (.scalar _, _) => none
  let scalars := cols.filterMap fun
    | (.scalar _, n) => some n
    | (.aggregate _, _) => none
  let terms := q.orderBy.zipIdx.filterMap fun (term, n) => match term.key with
    | .expression _ => some n
    | .output _ => none
  let call := fun d => arrangeThen d [g] fun rows => .ret (α := CallChoice) { rows := some rows }
  let read := fun (d : Decision) (_ : Nat) => selectOne d none (g.map some)
  let next := advance key (calls.length * g.length)
  let columns := advance next (aggregates.length * g.length)
  let order := advance columns scalars.length
  (readers g.length (fun d _ => call d) key calls).bind fun named =>
  (readers g.length (fun d _ => call d) next aggregates).bind fun direct =>
  (readers 1 read columns scalars).bind fun cs =>
  (readers 1 read order terms).bind fun ts =>
  (if q.having.isSome then read (advance order terms.length) 0 else .ret none).bind fun having =>
    .ret { calls := named, columns := direct, havingRow := having,
           columnRows := cs.filterMap fun (n, v) => v.map (n, ·)
           orderRows := ts.filterMap fun (n, v) => v.map (n, ·) }

/-- Group a sorted list by SQLite sort keys before projecting away
hidden expressions. Canonicalize only inside each tie for listed replies. -/
def ranking (q : Query) (rs : List Record) (canonical : Bool) : List GroupRows :=
  let sorted := Bags.stableSort q.recordOrder rs
  (Bags.Ranked.tieGroups (Bags.Ranked.ties q.recordOrder) sorted).map fun tie =>
    let rows := tie.map Prod.fst
    if canonical then Bags.stableSort (fun a b => (compareRows a b).isLE) rows else rows

/-- In a predicate-backed result the sample cuts in encounter order,
then sorts the survivors of each tie for delivery. Seed the insertion
permutation by sorting just this middle slice. Keep skipped and trailing
rows available for other schedules. -/
def sampleTies : List GroupRows → Nat → Nat → List GroupRows
  | [], _, _ => []
  | g :: gs, skip, keep =>
    let middle := (g.drop skip).take keep
    let sorted := Bags.stableSort (fun a b => (compareRows a b).isLE) middle
    (g.take skip ++ sorted ++ (g.drop skip).drop keep) ::
      sampleTies gs (skip - g.length) (keep - middle.length)

/-- Choose one legal order before cutting. Listed and predicate-backed
results differ only in which permutation is the zero replay. -/
def emit (key : Decision) (q : Query) (rs : List Record) (canonical : Bool) : Program Ops GroupRows :=
  let groups := ranking q rs canonical
  let keep := q.limit.getD groups.flatten.length
  if canonical then page key groups q.offset keep
  else arrangeThen key (sampleTies groups q.offset keep) fun xs => .ret ((xs.drop q.offset).take keep)

/-- One ordinary block. Skip internal choices when the shared certainty
tests prove one set of records. Otherwise decide the group readers first,
then select DISTINCT representatives from the records they actually made. -/
def block (key : Decision) (ctx : EvalContext) (q : Query) (rows : GroupRows) :
    Program Ops GroupRows :=
  if q.listableOn ctx rows then emit key q (q.uniqueRecords ctx rows) true
  else
    let kept := filtered ctx q rows
    let gs := if q.aggregate then queryGroups ctx q kept else []
    let width := (q.groupCalls.length + q.columns.length) * kept.length +
      q.columns.length + q.orderBy.length + 1
    let next := advance key (gs.length * width)
    (readers width (fun d g => groupChoices d q g) key gs).bind fun groups =>
      let found := records ctx q kept { groups }
      match q.distinct with
      | none => emit next q found false
      | some cols => arrangeThen next [found] fun xs =>
        emit (advance next found.length) q (distinctRecords cols xs) false

end BelaySqlite.Read
