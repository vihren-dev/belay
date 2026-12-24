module

public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! The TEMP trigger hash of SQLite 3.51.0. All buckets share one linked
list. A fresh bucket goes at the front of the list and a collision goes
immediately before the first entry in its bucket. The global list alone
therefore determines where the next name goes. See {lit}`src/hash.c`
and {lit}`sqlite3TriggerList` in {lit}`src/trigger.c`. -/

namespace Belay.Sqlite.Model

/-- Order of all loaded TEMP trigger names on one connection. Start with
{lit}`TriggerOrder.empty`. Preserve the bucket count across deletions until
the last name disappears. -/
structure TriggerOrder where
  private mk ::
  /-- Zero during linear lookup, otherwise the number of hash buckets. -/
  capacity : Nat
  /-- SQLite's global traversal list with each name's cached hash. -/
  entries : List (Identifier × UInt32)
  deriving Repr, DecidableEq

namespace TriggerOrder

/-- No loaded TEMP triggers. -/
def empty : TriggerOrder := ⟨0, []⟩

/-- SQLite's ASCII build clears bit 5 of each byte in {lit}`strHash`
and wraps each multiplication to 32 bits. -/
private def strHash (name : Identifier) : UInt32 :=
  name.bytes.foldl (fun hash byte => (hash + (byte &&& 0xdf).toUInt32) * 0x9e3779b1) 0

/-- Insert at the head of an existing bucket, or at the front of the
list for a new bucket or a hash that still uses linear lookup. -/
private def link (capacity : Nat) (entries : List (Identifier × UInt32))
    (entry : Identifier × UInt32) : List (Identifier × UInt32) :=
  if capacity == 0 then entry :: entries else
  let bucket := entry.2.toNat % capacity
  let (earlier, rest) := entries.span fun e => e.2.toNat % capacity != bucket
  if rest.isEmpty then entry :: entries else earlier ++ (entry :: rest)

/-- Before adding a new entry, reinsert the old list in traversal order
when SQLite grows the hash. The pinned 64-bit build has 16-byte buckets
and a 1024-byte allocation limit. Its allocator supplies 240 or 1024
bytes for these requests. A request at the cap leaves the order intact. -/
private def grow (order : TriggerOrder) : TriggerOrder :=
  let count := order.entries.length + 1
  let capacity := min (3 * count) (1024 / 16)
  if count >= 5 && count > 2 * order.capacity && capacity != order.capacity then
    ⟨capacity, order.entries.foldl (link capacity) []⟩
  else order

/-- Insert one TEMP trigger, including triggers on other tables and events.
Replacement of an existing key updates its spelling in place. -/
def insert (order : TriggerOrder) (name : Identifier) : TriggerOrder :=
  let entry := (name, strHash name)
  let matchesName := fun (e : Identifier × UInt32) => e.2 == entry.2 && e.1.sameName name
  if order.entries.any matchesName then
    ⟨order.capacity, order.entries.map fun e => if matchesName e then entry else e⟩
  else
    let grown := grow order
    ⟨grown.capacity, link grown.capacity grown.entries entry⟩

/-- Remove one trigger by its SQLite identifier. Erasing the last name
frees the buckets. -/
def erase (order : TriggerOrder) (name : Identifier) : TriggerOrder :=
  let kept := order.entries.filter fun e => !e.1.sameName name
  if kept.isEmpty then empty else ⟨order.capacity, kept⟩

/-- Reload the TEMP schema, supplying loaded names in catalog row order. -/
def reload (names : List Identifier) : TriggerOrder :=
  names.foldl insert empty

/-- Preparation of {lit}`RETURNING` inserts a transient TEMP trigger,
then removes it ({lit}`src/build.c`, {lit}`sqlite3AddReturning`).
Only the growth before that insertion can affect the real triggers. -/
def returning (order : TriggerOrder) : TriggerOrder :=
  grow order

/-- Names in the order of SQLite's hash scan. -/
def traversal (order : TriggerOrder) : List Identifier :=
  order.entries.map Prod.fst

/-- TEMP candidates for a MAIN table. SQLite prepends matches as it scans.
Filter this list by binding and event before the table's own triggers.
Triggers on a TEMP table use the table's own list instead. -/
def firingOrder (order : TriggerOrder) : List Identifier :=
  order.traversal.reverse

end TriggerOrder
end Belay.Sqlite.Model
