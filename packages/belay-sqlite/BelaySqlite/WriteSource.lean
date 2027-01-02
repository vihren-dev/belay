import BelaySqliteDomain.Write.Source

set_option doc.verso true

/-! SELECT as a write source. A writer can observe the identity of every
row that survives a page cut. Represent each surviving tie by a sorted
list, then give each of its arrangements to the bounded source listing.
This representation preserves statement replay order. -/

namespace BelaySqlite.Write
open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved

/-- Order a tie by the full cell representation, keeping every occurrence.
For example, SQL equality alone cannot identify a stored integer with a real. -/
def sortTie (rows : GroupRows) : GroupRows :=
  Bags.stableSort (fun a b => (compareRows a b).isLE) rows

/-- Distinct samples of the given width from one tie. Keep the order of
first occurrence so the same choices replay to the same rows. For example,
selecting one of two equal rows gives just one sample. -/
def takeTie (width : Nat) (rows : GroupRows) : List GroupRows :=
  ((Bags.Bag.sublistsOfLength (min width rows.length) rows).map sortTie).eraseDups

/-- All surviving groups under one OFFSET and LIMIT. Skip whole ties
without enumerating them. Inside a cut tie every subset of the required
size can occupy the retained positions. Use zero and no limit for all rows. -/
def windows : Nat → Option Nat → List GroupRows → List (List GroupRows)
  | _, _, [] => [[]]
  | skip, limit, g :: gs =>
    if g.length ≤ skip then windows (skip - g.length) limit gs
    else match limit with
      | none => (takeTie (g.length - skip) g).map (· :: gs.map sortTie)
      | some 0 => [[]]
      | some (n + 1) =>
        let used := min (n + 1) (g.length - skip)
        let tails := windows 0 (some (n + 1 - used)) gs
        (takeTie used g).flatMap fun kept => tails.map (kept :: ·)

/-- A tie with all equal rows has only one visible order. Use one
singleton per occurrence to avoid generating duplicate permutations.
An empty group contributes no rows. -/
def expandTie (rows : GroupRows) : List GroupRows :=
  if rows.all (fun x => rows.all (fun y => x == y)) then rows.map (fun x => [x]) else [rows]

/-- Put the query sample first, followed by every other visible order.
For example, LIMIT one on two distinct tied rows gives two productions.
Call through {name}`Query.windowProductionsUsing` to check the listing budget. -/
def orders (ctx : EvalContext) (q : Query) (rows : GroupRows) : List GroupRows :=
  let groups := q.tieGroupRows ctx rows
  (q.results ctx rows :: (windows q.offset q.limit groups).flatMap fun rank =>
    groupOrders (rank.flatMap expandTie)).eraseDups

/-- Resolve a source once and retain each permitted order, including
an absent entry when that order has no supported execution. Outer absence
means the source itself cannot be listed. Pass true for a pull consumer
and false to collect all rows before the first write. -/
def attempts (context : EvalContext) (query : Query) (database : Database) (streaming : Bool) :
    Option (List (Option SourceProduction)) :=
  query.productionAttemptsUsing context database streaming fun source =>
    query.windowProductionsUsing context source streaming fun bound =>
      bound.preferredOrdersUsing context source.rows (orders context bound source.rows)

end BelaySqlite.Write
