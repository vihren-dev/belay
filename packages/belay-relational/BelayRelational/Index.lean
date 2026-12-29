import BelayRelational.Keys
import Std.Data.HashMap.Basic

set_option doc.verso true

/-! A reusable ordered multimap. The specification is a scan, even for
clients that use a different physical index. -/
namespace Belay.Relational.Index
variable {A B K : Type} [DecidableEq K] [Hashable K]

/-- Store a list per hash key. Use a key with lawful equality and hashing. Do not rely on table
iteration order. -/
abbrev Table (K B : Type) [DecidableEq K] [Hashable K] := Std.HashMap K (List B)

/-- Return all candidates in stored order, defaulting to an empty list for a missing bucket. -/
def probe (m : Table K B) (k : K) := m[k]?.getD []

/-- For every key the stored list must equal the corresponding scan of this input in order, including
duplicates. An absent key must give an empty list. -/
def Valid (key : B → K) (m : Table K B) (ys : List B) :=
  ∀ k, probe m k = Keys.members key ys k

/-- Prepend one row to its bucket. Use this when prepending to the source enumeration. -/
def push (key : B → K) (m : Table K B) (y : B) : Table K B :=
  let k := key y
  m.insert k (y :: probe m k)

/-- Construct an ordered table with one right fold. Empty input builds an empty table. -/
def build (key : B → K) (ys : List B) : Table K B :=
  ys.foldr (fun y m => push key m y) ∅

/-- Recheck every candidate in one bucket. Use a constant true predicate to keep the complete bucket. -/
def lookup (m : Table K B) (k : K) (keep : B → Bool) :=
  (probe m k).filter keep

/-- For each left row, pair it with the passing candidates in its bucket. A coarse key needs a
residual predicate. -/
def join (m : Table K B) (left : A → K) (p : A → B → Bool) (xs : List A) :=
  xs.flatMap fun x => (lookup m (left x) (p x)).map (Prod.mk x)

/-- Keep left rows whose bucket has no passing candidate. For global blockers such as a missing SQL
key, account for the global condition separately. -/
def anti (m : Table K B) (left : A → K) (p : A → B → Bool) (xs : List A) :=
  xs.filter fun x => !((probe m (left x)).any (p x))

open BelayFoundations
variable {I J : Type}

/-- Restore the ordered family of occurrences for one bucket of a valid table. Existing IDs survive
even when payloads repeat. -/
def fiber (r : Family J B) (key : B → K) (m : Table K (Occurrence J B))
    (h : Valid (key ∘ Occurrence.value) m r.occurrences) (k : K) : Family J B where
  occurrences := probe m k
  unique := by
    rw [h]
    exact (Keys.fiber key r k).unique

/-- Join into pairs of occurrences using a table certified for the current right input. The output
preserves both sides' IDs. -/
def joinFamily (l : Family I A) (r : Family J B) (left : A → K) (key : B → K)
    (p : A → B → Bool) (m : Table K (Occurrence J B))
    (h : Valid (key ∘ Occurrence.value) m r.occurrences) :=
  l.bind fun a => ((fiber r key m h (left a)).select (p a)).project (Prod.mk a)

/-! For integer keys a table of names has type {lean}`Table Nat String`. -/

end Belay.Relational.Index
