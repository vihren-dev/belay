import Std.Data.HashMap.Lemmas
import BelayRelational.Index
import BelayRelational.Keys.Laws
import BelayRelational.Observation

set_option doc.verso true

/-! Exact ordered lookup, weaker observations and the Finite bridge. -/
namespace Belay.Relational.Index
open BelayFoundations Observation
variable {A B K I J : Type}

/-- If every passing candidate belongs to the source and some candidate passes, the source contains a
match. Failing candidates require no evidence. Proof sketch. Transfer the successful witness to the
source. -/
theorem hit {ys cs : List B} {p : B → Bool}
    (genuine : ∀ b ∈ cs, p b → b ∈ ys) (h : cs.any p) : ys.any p := by
  obtain ⟨b,hb,hp⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨b,genuine b hb hp,hp⟩

/-- If every source match belongs to the candidates and no candidate passes, no source row passes. No
condition is imposed on nonmatches. Proof sketch. A source hit would imply a candidate hit. -/
theorem miss {ys cs : List B} {p : B → Bool}
    (cover : ∀ b ∈ ys, p b → b ∈ cs) (h : ¬ cs.any p) : ¬ ys.any p :=
  fun found => h (hit cover found)

/-- If passing candidates are genuine and all source matches are covered, both lists give the same
existence answer. Repeated hits are harmless. Proof sketch. Apply the hit implication in both
directions. -/
theorem existence {ys cs : List B} {p : B → Bool}
    (genuine : ∀ b ∈ cs, p b → b ∈ ys) (cover : ∀ b ∈ ys, p b → b ∈ cs) :
    cs.any p = ys.any p := Bool.eq_iff_iff.mpr ⟨hit genuine,hit cover⟩

variable [DecidableEq K] [Hashable K] {key : B → K} {ys : List B} {m : Table K B}

/-- For any classifier the empty table is valid for the empty list. Proof sketch. Every probe and
every class scan returns an empty list. -/
theorem empty (key : B → K) : Valid key ∅ [] := by
  intro k
  simp [probe, Keys.members]

/-- Given a valid table, inserting one row at the front gives a valid table for the prepended source.
Proof sketch. Split on whether the queried key matches the inserted key and use the old bucket
equation. -/
theorem Valid.push (h : Valid key m ys) (y : B) :
    Valid key (Index.push key m y) (y :: ys) := by
  intro k
  unfold Index.push probe
  rw [Std.HashMap.getElem?_insert]
  by_cases e : key y = k
  · subst k
    simpa [Keys.members, probe] using h (key y)
  · simpa [e, Keys.members, probe] using h k

/-- For every classifier and input the built table agrees with every scanned class. Proof sketch.
Induct on the input using the empty and insertion laws. -/
theorem valid_build (key : B → K) (ys : List B) : Valid key (build key ys) ys := by
  induction ys with
  | nil => exact empty key
  | cons y ys ih => exact ih.push y

/-- Given a valid table, if every matching source row belongs to the queried bucket, rechecking that
bucket gives the entire filtered list in order. With no matches the premise is vacuous. Proof sketch.
Replace the probe by a scan and eliminate the key check on successful rows. -/
theorem Valid.lookup (h : Valid key m ys) (k : K) (p : B → Bool)
    (cover : ∀ b ∈ ys, p b → key b = k) : Index.lookup m k p = ys.filter p := by
  rw [Index.lookup, h, Keys.members, List.filter_filter]
  apply List.filter_congr
  intro b hb
  cases e : p b <;> simp [*, cover b hb]

/-- For a valid table, rechecking a bucket equals filtering the source exactly when all passing source rows have that key. Proof sketch. For necessity recover the key from membership in the equal result. For sufficiency apply {name}`Valid.lookup`. -/
theorem Valid.lookup_iff (h : Valid key m ys) (k : K) (p : B → Bool) :
    Index.lookup m k p = ys.filter p ↔ ∀ b ∈ ys, p b → key b = k := by
  refine ⟨?_,h.lookup k p⟩
  intro eq b hb hp
  have found : b ∈ Index.lookup m k p := eq.symm ▸ List.mem_filter.mpr ⟨hb,hp⟩
  have candidate := (List.mem_filter.mp found).1
  rw [h] at candidate
  exact ((Keys.mem_members ..).mp candidate).2

/-- Under validity and coverage of all passing source rows by the queried key, the bucket and source
have equal match counts, including duplicates. Proof sketch. Take lengths in the exact lookup
equation. -/
theorem Valid.count (h : Valid key m ys) (k : K) (p : B → Bool)
    (cover : ∀ b ∈ ys, p b → key b = k) :
    (probe m k).countP p = ys.countP p := by
  simpa only [Index.lookup,List.countP_eq_length_filter] using congrArg List.length (h.lookup k p cover)

/-- Under validity and coverage of all passing source rows, the first bucket match is the first source
match, with no result when both fail. Proof sketch. Take optional heads in the exact lookup equation.
-/
theorem Valid.first (h : Valid key m ys) (k : K) (p : B → Bool)
    (cover : ∀ b ∈ ys, p b → key b = k) :
    (probe m k).find? p = ys.find? p := by
  simpa only [Index.lookup,List.head?_filter] using congrArg List.head? (h.lookup k p cover)

/-- Under validity and coverage of all source matches, a bucket contains a passing row exactly when
the source does. Proof sketch. Use class membership to establish genuine and complete candidates. -/
theorem Valid.any (h : Valid key m ys) (k : K) (p : B → Bool)
    (cover : ∀ b ∈ ys, p b → key b = k) :
    (probe m k).any p = ys.any p := by
  rw [h]
  exact existence (fun _ hb _ => ((Keys.mem_members ..).mp hb).1)
    (fun b hb hp => (Keys.mem_members ..).mpr ⟨hb,cover b hb hp⟩)

variable {left : A → K} {p : A → B → Bool}

/-- Given a valid table and equal keys for every matching pair, the indexed join equals the full
left-major nested loop, including repeated pairs. Proof sketch. Replace each lookup by its full scan
using key coverage. -/
theorem Valid.join (h : Valid key m ys) (cover : Keys.Covers (fun a b => p a b) left key)
    (xs : List A) : Index.join m left p xs =
      xs.flatMap fun a => (ys.filter (p a)).map (Prod.mk a) := by
  have e (a : A) := h.lookup (left a) (p a) (fun b _ hp => (cover a b hp).symm)
  simp only [Index.join,e]

/-- Given a valid table and equal keys for every blocking pair, the anti-join keeps exactly the left
rows with no blocker in the entire right input. An empty right side keeps all rows. Proof sketch.
Replace each bucket existence check by a source check. -/
theorem Valid.anti (h : Valid key m ys) (cover : Keys.Covers (fun a b => p a b) left key)
    (xs : List A) : Index.anti m left p xs = xs.filter fun a => !(ys.any (p a)) := by
  have e (a : A) := h.any (left a) (p a) (fun b _ hp => (cover a b hp).symm)
  simp only [Index.anti,e]

/-- For fixed left rows and a covered predicate, use a built table to decode the complete nested-loop
result. Use direct lookup if no certificate is needed. -/
def joinRule (left : A → K) (key : B → K) (p : A → B → Bool)
    (cover : Keys.Covers (fun a b => p a b) left key) (xs : List A) :
    Rule (build key) (fun ys => xs.flatMap fun a => (ys.filter (p a)).map (Prod.mk a)) :=
  ⟨fun table => join table left p xs, fun rows => (valid_build key rows).join cover xs⟩

/-- At every key in any valid table the bucket length is the key's multiplicity in the projected source, zero when absent. Proof sketch. Replace the probe by class membership and use {name}`Keys.size`. -/
theorem Valid.size (h : Valid key m ys) (k : K) :
    (probe m k).length = ListModel.bag (ys.map key) k := by
  rw [h, Keys.size]

/-- For every valid occurrence table the reconstructed bucket equals the source fiber with the same
keys, payloads and enumeration. Proof sketch. Use the validity equation on occurrence lists and family
extensionality. -/
theorem fiber_eq (r : Family J B) (key : B → K) (m : Table K (Occurrence J B))
    (h : Valid (key ∘ Occurrence.value) m r.occurrences) (k : K) :
    fiber r key m h k = Keys.fiber key r k :=
  Family.ext (h k)

/-- Under key coverage and validity for this right input, the indexed join equals direct ordered
expansion, preserving IDs and all duplicates. Proof sketch. Replace each selected occurrence bucket by
its direct scan and substitute in the expansion. -/
theorem joinFamily_eq (l : Family I A) (r : Family J B)
    (cover : Keys.Covers (fun a b => p a b) left key) (m : Table K (Occurrence J B))
    (h : Valid (key ∘ Occurrence.value) m r.occurrences) :
    joinFamily l r left key p m h =
      l.bind fun a => (r.select (p a)).project (Prod.mk a) := by
  have e (a : A) : (fiber r key m h (left a)).select (p a) = r.select (p a) :=
    Family.ext (h.lookup (left a) (p a ∘ Occurrence.value)
      (fun o _ hp => (cover a o.value hp).symm))
  simp only [joinFamily,e]

omit [Hashable K] in
/-- An observation determines each admissible single probe exactly when it determines the list of
answers to every finite sequence of admissible probes. If no key is admissible only the empty list
remains. Proof sketch. Map pointwise answers over the list. In the converse test singleton lists. -/
theorem sufficient {O R : Type} (key : B → K) (see : List B → O) (allowed : K → Prop)
    (keep : List B → R) :
    let read := fun (xs : List B) (k : Subtype allowed) => see (Keys.members key xs k.val)
    Summary.Enough keep read ↔
      ∀ ks : List (Subtype allowed), Summary.Enough keep (fun xs => ks.map (read xs)) := by
  intro read
  constructor
  · intro h ks xs zs e
    exact congrArg (fun f => ks.map f) (h xs zs e)
  · intro h xs zs e
    funext k
    simpa using h [k] xs zs e

end Belay.Relational.Index
