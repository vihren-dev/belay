import BelayFoundations.Math.ListModel

set_option doc.verso true

/-! Finite families keep the identity of each occurrence through transformations. -/
namespace Belay.Relational
open BelayFoundations

/-- A finite list of occurrences with unique keys. Two sales can have the same price and different
IDs. Use natural positions for an unkeyed input. -/
structure Family (I A : Type) where
  /-- Source order with one key and payload per entry. Use the empty list for no rows. -/
  occurrences : List (Occurrence I A)
  /-- No two entries anywhere in the list have equal keys. An empty list needs no comparisons. -/
  unique : (occurrences.map Occurrence.key).Nodup

namespace Family
variable {I J A B C : Type}

/-- Return the active keys in encounter order. Filtering IDs 1 and 3 out of four zero-based positions
leaves 0 and 2. -/
def domain (r : Family I A) : Weighted.Domain I :=
  ⟨r.occurrences.map Occurrence.key, r.unique⟩

/-- Forget the keys and retain order and duplicates. Use this for a list consumer such as a displayed
page. -/
def rows (r : Family I A) := r.occurrences.map Occurrence.value

/-- A family with no rows. Use it for an absent branch even if there is no possible payload. -/
def empty : Family I A := ⟨[], by simp⟩

/-- Keep a caller-supplied ID on one row, for example a sale keyed by its receipt number. -/
def single (i : I) (a : A) : Family I A := ⟨[⟨i,a⟩], by simp⟩

/-- Visit each active ID once with its membership proof. Use a constant function for a uniform column.
-/
def tabulate (d : Weighted.Domain I) (f : ∀ i, i ∈ d.ids → A) : Family I A where
  occurrences := d.ids.attach.map fun i => ⟨i.val, f i.val i.property⟩
  unique := by simpa [List.map_map, Function.comp_def] using d.unique

/-- Assign zero-based IDs before filtering. For example, two equal rows get distinct IDs 0 and 1. -/
def ofList (xs : List A) : Family Nat A where
  occurrences := xs.zipIdx.map fun (a,i) => ⟨i,a⟩
  unique := by
    rw [List.map_map]
    change (xs.zipIdx.map Prod.snd).Nodup
    rw [List.zipIdx_map_snd, ← List.range_eq_range']
    exact List.nodup_range

/-- Look up one ID. An absent key gives no result, while a present optional payload can itself be
missing. -/
def lookup? [DecidableEq I] (r : Family I A) (i : I) :=
  (r.occurrences.find? fun o => decide (o.key = i)).map Occurrence.value

/-- Apply the same function to every payload and preserve IDs, for example extract a price. Use the
identity to keep complete rows. -/
def project (r : Family I A) (f : A → B) : Family I B where
  occurrences := r.occurrences.map fun o => ⟨o.key, f o.value⟩
  unique := by simpa [Function.comp_def] using r.unique

/-- Keep occurrences passing the test in their original order. Use this when a predicate such as even
source position needs the key. -/
def restrict (r : Family I A) (p : Occurrence I A → Bool) : Family I A where
  occurrences := r.occurrences.filter p
  unique := (List.Sublist.map Occurrence.key List.filter_sublist).nodup r.unique

/-- Keep rows satisfying a payload test, for example positive quantities. A constant true test keeps
all rows. -/
def select (r : Family I A) (p : A → Bool) := r.restrict (p ∘ Occurrence.value)

/-- Append the right input after the left and tag each key by side. A self-union keeps both copies of
each row. -/
def unionAll (r : Family I A) (s : Family J A) : Family (Sum I J) A where
  occurrences := (r.occurrences.map fun o => ⟨.inl o.key,o.value⟩) ++
    s.occurrences.map fun o => ⟨.inr o.key,o.value⟩
  unique := by
    simp only [List.map_append, List.map_map, Function.comp_def, List.Nodup,
      List.pairwise_append, List.pairwise_map]
    exact ⟨(List.pairwise_map.mp r.unique).imp (by simp),
      (List.pairwise_map.mp s.unique).imp (by simp), by simp⟩

/-- Expand each parent with access to its key and value. For example, line numbers need only be unique
within one invoice. -/
def extend (r : Family I A) {K : I → Type} (k : ∀ i, A → Family (K i) B) :
    Family (Sigma K) B where
  occurrences := r.occurrences.flatMap fun o =>
    (k o.key o.value).occurrences.map fun c => ⟨⟨o.key,c.key⟩, c.value⟩
  unique := by
    apply List.pairwise_map.mpr
    apply List.pairwise_flatMap.mpr
    constructor
    · intro o _
      apply List.pairwise_map.mpr
      exact (List.pairwise_map.mp (k o.key o.value).unique).imp
        (fun h eq => h (eq_of_heq (Sigma.mk.inj eq).2))
    · apply List.Pairwise.imp _ (List.pairwise_map.mp r.unique)
      intro a b h x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fun eq => h (Sigma.mk.inj eq).1

/-- Expand by payload into families with a common child key type. The parent ID still distinguishes
children of repeated parents. -/
def bind (r : Family I A) (k : A → Family J B) : Family (Σ _ : I, J) B :=
  r.extend (K := fun _ => J) fun _ a => k a

/-- Pair every left row with every right row in left-major order. An empty side produces no pairs. -/
def product (r : Family I A) (s : Family J B) :=
  r.bind fun a => s.project (Prod.mk a)

/-- Two families satisfy this predicate exactly when their payload lists are permutations. Reordering
two sales preserves the bag even when their IDs differ. -/
def SameBag (r : Family I A) (s : Family J A) := r.rows.Perm s.rows

end Family
/-! For example, {assert}`(Family.ofList [3,3]).rows = [3,3]`. -/

end Belay.Relational
