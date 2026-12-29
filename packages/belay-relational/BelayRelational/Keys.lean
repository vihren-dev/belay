import BelayRelational.Finite

set_option doc.verso true

/-! Classification and witnessed selection in one fixed input. -/
namespace Belay.Relational.Keys
open BelayFoundations
variable {A B I K : Type}

/-- Group two inputs exactly when the function gives equal labels, for example their department IDs.
Use identity for ordinary equality. -/
def byKey (f : A → K) : Setoid A where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- For every input pair the labels coincide if and only if the given equivalence relates them. With
no inputs there are no pairs to check. -/
def Exact (s : Setoid A) (f : A → K) :=
  ∀ x y, f x = f y ↔ s.r x y

/-- Choose a canonical input in each equivalence class, for example a fixed spelling. Use an exact key
instead when no canonical input is needed. -/
structure Normalizer (s : Setoid A) where
  /-- Map each input to its canonical representative. Identity suffices for equality. -/
  norm : A → A
  /-- For every input the canonical result is equivalent to that input. -/
  preserves : ∀ a, s.r (norm a) a
  /-- For every related pair the canonical results are equal. Unrelated pairs impose no obligation
  here. -/
  consistent : ∀ a b, s.r a b → norm a = norm b

/-- For every pair satisfying the predicate, the left and right keys must agree. Nonmatches impose no
constraint. A coarse bucket therefore requires a residual check. -/
def Covers (p : A → B → Prop) (left : A → K) (right : B → K) :=
  ∀ a b, p a b → left a = right b

variable [DecidableEq K]

/-- Removing duplicates leaves no repeated key. Proof sketch. Exclude the head from the tail and
recurse on the shorter list. -/
private theorem unique (ys : List K) : ys.eraseDups.Nodup := by
  cases ys with
  | nil => simp
  | cons a t =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],unique _⟩
termination_by ys.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- List each key at its first appearance. For example, the keys 1, 2, 1 give 1, 2. Equality tests can
take quadratic work. -/
def labels (k : A → K) (xs : List A) : Weighted.Domain K :=
  ⟨(xs.map k).eraseDups,unique _⟩

/-- Stable list restriction to one key. An absent key produces an empty list. -/
def members (k : A → K) (xs : List A) (c : K) :=
  xs.filter fun x => decide (k x = c)

/-- A label is present exactly when some input payload maps to it. An empty input supplies no witness.
Proof sketch. Reduce deduplicated membership to membership of a mapped list. -/
@[simp] theorem mem_labels (k : A → K) (xs : List A) (c : K) :
    c ∈ (labels k xs).ids ↔ ∃ a ∈ xs, k a = c := by simp [labels,List.mem_eraseDups]

/-- Select all original occurrences in one class without changing IDs. Use this for a single
department. -/
def fiber (k : A → K) (r : Family I A) (c : K) :=
  r.select fun x => decide (k x = c)

/-- Tabulate one family of occurrences per present label. Each class scans the source. Prefer an index
for many repeated lookups. -/
def groups (k : A → K) (r : Family I A) :=
  Family.tabulate (labels k r.rows) fun c _ => fiber k r c

/-- An occurrence belongs to the requested class exactly when it is present and its payload has that
key. Proof sketch. Expand selection into a filter and reduce the equality decision. -/
theorem mem_fiber (k : A → K) (r : Family I A) (c : K) (o : Occurrence I A) :
    o ∈ (fiber k r c).occurrences ↔ o ∈ r.occurrences ∧ k o.value = c := by
  simp [fiber, Family.select, Family.restrict]

/-- A label with evidence of a source row. Use this when a caller must choose a member. Empty input
has no such label. -/
abbrev Present (k : A → K) (r : Family I A) := {c // c ∈ (labels k r.rows).ids}

/-- A source occurrence with a membership proof, for example a concrete invoice line in its input. -/
abbrev Active (r : Family I A) := {o // o ∈ r.occurrences}

/-- Send an active occurrence to its present label. Use this to recover a class without a separate
lookup. -/
def classify (k : A → K) {r : Family I A} (o : Active r) : Present k r :=
  ⟨k o.val.value, (mem_labels ..).mpr ⟨_, List.mem_map.mpr ⟨_,o.property,rfl⟩,rfl⟩⟩

/-- Select one source occurrence per present class. Share the selection across columns that must come
from the same row. The empty family requires no picks. -/
structure Section (k : A → K) (r : Family I A) where
  /-- Return the selected active occurrence for each present label, for example the first sale in each
  department. -/
  pick : Present k r → Active r
  /-- For every present label the selected row must classify back to that label. This is vacuous for
  empty input. -/
  witness : ∀ c, classify k (pick c) = c

/-- For every present class its occurrence list is nonempty. There is no claim about absent labels.
Proof sketch. Recover a row witnessing label membership and show it belongs to the fiber. -/
theorem nonempty (k : A → K) (r : Family I A) (c : Present k r) :
    (fiber k r c.val).occurrences ≠ [] := by
  obtain ⟨a,ha,e⟩ := (mem_labels ..).mp c.property
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
  exact List.ne_nil_of_mem ((mem_fiber k r c.val o).mpr ⟨ho,e⟩)

/-- Supply a valid zero-based position per present class. Use zero for the first member. Absent
classes require no default. -/
def choose (k : A → K) (r : Family I A)
    (pos : ∀ c : Present k r, Fin (fiber k r c.val).occurrences.length) : Section k r :=
  let get := fun c : Present k r => (fiber k r c.val).occurrences.get (pos c)
  have h : ∀ c, get c ∈ r.occurrences ∧ k (get c).value = c.val :=
    fun _ => (mem_fiber ..).mp (List.get_mem _ _)
  ⟨fun c => ⟨get c,(h c).1⟩, fun c => Subtype.ext (h c).2⟩

/-- Select position zero in every nonempty class. Reordering the source may change the result. -/
def first (k : A → K) (r : Family I A) : Section k r :=
  choose k r fun c => ⟨0,List.length_pos_iff.mpr (nonempty k r c)⟩

/-- Keep the class as the outer key and the chosen source occurrence as the payload. Project the
latter to display its original ID. -/
def representatives {k : A → K} {r : Family I A} (s : Section k r) :
    Family K (Occurrence I A) :=
  Family.tabulate (labels k r.rows) fun c h => (s.pick ⟨c,h⟩).val

/-! With the identity key, {lean}`members id [1,2,1] 1` returns the two ones. -/

/-- Look up a class position. Earlier entries take precedence and absent keys use zero. -/
def position (codes : List (K × Nat)) (c : K) := (codes.lookup c).getD 0

variable (k : A → K) (r : Family I A)

/-- Select each present class position modulo its size. An absent key defaults to the first row. Empty
input yields the empty section. -/
def chooseMod (codes : List (K × Nat)) : Keys.Section k r :=
  Keys.choose k r fun c =>
    ⟨_,Nat.mod_lt (position codes c.val) (List.length_pos_iff.mpr (Keys.nonempty k r c))⟩

end Belay.Relational.Keys
