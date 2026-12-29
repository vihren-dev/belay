import BelayRelational.Finite

set_option doc.verso true

/-! Equations for observing and composing finite families. -/
namespace Belay.Relational.Family
open BelayFoundations
variable {I J A B C : Type}

/-- For every list, erasing the positions added by {name}`ofList` recovers the original list, including repeats. Proof sketch. Project the first coordinates of the indexed pairs. -/
@[simp] theorem rows_ofList (xs : List A) : (ofList xs).rows = xs := by
  rw [rows, ofList, List.map_map]
  exact List.zipIdx_map_fst 0 xs

/-- For every list of length n, the domain of {name}`ofList` lists exactly the positions from zero through n minus one. For zero rows it is empty. Proof sketch. Project the second coordinates of the indexed pairs. -/
theorem ids_ofList (xs : List A) : (ofList xs).domain.ids = List.range xs.length := by
  simp only [domain, ofList, List.map_map]
  change xs.zipIdx.map Prod.snd = _
  simp [List.zipIdx_map_snd, List.range_eq_range']

/-- For every unique domain and value function, the domain of the tabulated family equals the supplied
domain in order. Proof sketch. Erase the proofs attached to the keys. -/
@[simp] theorem domain_tabulate (d : Weighted.Domain I) (f : ∀ i, i ∈ d.ids → A) :
    (tabulate d f).domain = d := by
  cases d
  simp [tabulate, domain, Function.comp_def]

/-- Two families of the same type with equal occurrence lists are equal. Proof sketch. Destructure
both families and use proof irrelevance for uniqueness. -/
theorem ext {r s : Family I A} (h : r.occurrences = s.occurrences) : r = s := by
  cases r
  cases s
  simp only [Family.mk.injEq] at *
  exact h

/-- For every family and key, lookup returns no entry exactly when the key is outside its domain.
Proof sketch. Express failed search as absence of any matching key. -/
@[simp] theorem lookup_none [DecidableEq I] (r : Family I A) (i : I) :
    r.lookup? i = none ↔ i ∉ r.domain.ids := by
  simp [lookup?, domain, List.find?_eq_none]

/-- For every family, key and payload, lookup returns that payload exactly when the corresponding
occurrence belongs to the family. Proof sketch. Induct on the list. A matching head excludes every
later copy of the key by uniqueness. Otherwise reduce to the tail. -/
theorem lookup_some [DecidableEq I] (r : Family I A) (i : I) (a : A) :
    r.lookup? i = some a ↔ Occurrence.mk i a ∈ r.occurrences := by
  obtain ⟨xs,h⟩ := r
  change ((xs.find? fun o => decide (o.key = i)).map Occurrence.value = some a) ↔ _
  induction xs with
  | nil => simp
  | cons o xs ih =>
    obtain ⟨j,b⟩ := o
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hj : j = i
    · subst j
      have ha : Occurrence.mk i a ∉ xs := fun ha => h.1 (List.mem_map.mpr ⟨_,ha,rfl⟩)
      simp [ha, eq_comm]
    · simpa [hj, Ne.symm hj] using ih h.2

/-- For every projection, the result has exactly the input IDs in order, even when values collide.
Proof sketch. Compose the two list maps and simplify the key projection. -/
@[simp] theorem ids_project (r : Family I A) (f : A → B) :
    (r.project f).domain.ids = r.domain.ids := by
  simp [domain, project, Function.comp_def]

/-- For every family and two successive payload functions, the projected family equals a single
projection by their composition. Proof sketch. Compare occurrence lists using composition of maps. -/
theorem project_project (r : Family I A) (f : A → B) (g : B → C) :
    (r.project f).project g = r.project (g ∘ f) := by
  apply ext
  simp [project, Function.comp_def]

/-- For every projection, erasing IDs afterward gives the input payloads mapped by that function.
Proof sketch. Compose the maps and retain the payload component. -/
@[simp] theorem rows_project (r : Family I A) (f : A → B) :
    (r.project f).rows = r.rows.map f := by simp [project, rows, Function.comp_def]

/-- For every payload test, the selected payloads equal the original list filtered by the test. Proof
sketch. Commute filtering with the payload projection. -/
@[simp] theorem rows_select (r : Family I A) (p : A → Bool) :
    (r.select p).rows = r.rows.filter p := by
  simp [select, restrict, rows, List.filter_map]

/-- For any two inputs, the payloads of their tagged union are the left payloads followed by the right
payloads. Proof sketch. Distribute projection over append and discard both tags. -/
@[simp] theorem rows_unionAll (r : Family I A) (s : Family J A) :
    (r.unionAll s).rows = r.rows ++ s.rows := by simp [rows, unionAll, Function.comp_def]

/-- A child value at a given parent and local ID occurs exactly when some parent payload occurs at
that parent ID and its expansion contains that child at the local ID. Proof sketch. Unpack flattened
membership. Equality of paired IDs first identifies the parent, then the local key. -/
theorem mem_extend (r : Family I A) {K : I → Type} (k : ∀ i, A → Family (K i) B)
    (i : I) (j : K i) (b : B) :
    Occurrence.mk ⟨i,j⟩ b ∈ (r.extend k).occurrences ↔
      ∃ a, Occurrence.mk i a ∈ r.occurrences ∧ Occurrence.mk j b ∈ (k i a).occurrences := by
  simp only [extend, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨_,a⟩,ha,⟨_,_⟩,hb,e⟩
    cases e
    exact ⟨a,ha,hb⟩
  · rintro ⟨a,ha,hb⟩
    exact ⟨_,ha,_,hb,rfl⟩

/-- For every dependent expansion, the payload list concatenates the children obtained from each
original occurrence in order. Proof sketch. Push the payload map through the flattened child lists. -/
theorem rows_extend (r : Family I A) {K : I → Type} (k : ∀ i, A → Family (K i) B) :
    (r.extend k).rows = r.occurrences.flatMap fun o => (k o.key o.value).rows := by
  simp [rows, extend, List.map_flatMap, Function.comp_def]

/-- For every payload expansion, erasing keys gives the list obtained by concatenating the child payloads for each input payload. Proof sketch. Specialize {name}`rows_extend` and remove the unused parent key. -/
@[simp] theorem rows_bind (r : Family I A) (k : A → Family J B) :
    (r.bind k).rows = r.rows.flatMap fun a => (k a).rows := by
  rw [bind, rows_extend]
  simp [rows, List.flatMap_map]

/-- The empty family has an empty payload list for all key and payload types. Proof sketch. Reduce the
map over the empty list. -/
@[simp] theorem rows_empty : (empty : Family I A).rows = [] := rfl

/-- For every key and value, a singleton has exactly that one payload. Proof sketch. Reduce the
projection of the single entry. -/
@[simp] theorem rows_single (i : I) (a : A) : (single i a).rows = [a] := rfl

/-- For any occurrence and test, the restricted family contains the occurrence exactly when it was
present and passed the test. Proof sketch. Use the list filter membership law. -/
theorem mem_restrict (r : Family I A) (p : Occurrence I A → Bool) (o : Occurrence I A) :
    o ∈ (r.restrict p).occurrences ↔ o ∈ r.occurrences ∧ p o := List.mem_filter

/-- For any two families, the product lists all pairs for the first left row before proceeding to the next, in right input order. Proof sketch. Expand the product with {name}`rows_bind` and {name}`rows_project`. -/
@[simp] theorem rows_product (r : Family I A) (s : Family J B) :
    (r.product s).rows = r.rows.flatMap fun a => s.rows.map (Prod.mk a) := by
  simp [product]

/-- For every projection and target test, selecting after projection equals projecting the rows that
pass the composed test, including their IDs. Proof sketch. Commute list filter and map inside the
occurrence lists. -/
theorem select_project (r : Family I A) (f : A → B) (p : B → Bool) :
    (r.project f).select p = (r.select (p ∘ f)).project f := by
  apply ext
  simp [select, restrict, project, List.filter_map, Function.comp_def]

/-- With decidable payload equality, two families have the same bag exactly when their multiplicity
functions agree everywhere. Proof sketch. Use the list permutation criterion by counts and function
extensionality. -/
theorem sameBag_iff [DecidableEq A] (r : Family I A) (s : Family J A) :
    r.SameBag s ↔ ListModel.bag r.rows = ListModel.bag s.rows := by
  rw [SameBag, List.perm_iff_count, funext_iff]
  rfl

/-- For any two successive payload expansions, expanding each child before concatenation gives the
same payload order. The path types may differ. Proof sketch. Reduce both sides to associative list
expansion. -/
theorem bind_assoc {K : Type} (r : Family I A) (k : A → Family J B) (g : B → Family K C) :
    ((r.bind k).bind g).rows = (r.bind fun a => (k a).bind g).rows := by
  simp [List.flatMap_assoc]

/-- With decidable output equality, the multiplicity of any output is the sum of its multiplicities in
all child lists, once per parent occurrence. Proof sketch. Count the element in a flattened list. -/
theorem bind_bag [DecidableEq B] (r : Family I A) (k : A → Family J B) (b : B) :
    ListModel.bag (r.bind k).rows b =
      (r.rows.map fun a => ListModel.bag (k a).rows b).sum := by
  simp [ListModel.bag, List.count_flatMap, Function.comp_def]

/-- For any expansion, an output is present exactly when some present parent has that output in its
child list. With no parents there is no witness. Proof sketch. Expand membership of the flattened
list. -/
theorem bind_support (r : Family I A) (k : A → Family J B) (b : B) :
    ListModel.support (r.bind k).rows b ↔
      ∃ a ∈ r.rows, ListModel.support (k a).rows b := by
  rw [rows_bind]
  exact List.mem_flatMap

/-- For every expansion, its row count is the sum of child counts, including repeated parents. Proof
sketch. Use the length formula for concatenated lists. -/
theorem bind_length (r : Family I A) (k : A → Family J B) :
    (r.bind k).rows.length = (r.rows.map fun a => (k a).rows.length).sum := by
  rw [rows_bind, List.length_flatMap]

/-- For any expansion and test, some output passes exactly when some parent has a passing child. Both
answers are false on empty input. Proof sketch. Distribute existential list search over expansion. -/
theorem bind_any (r : Family I A) (k : A → Family J B) (p : B → Bool) :
    (r.bind k).rows.any p = r.rows.any fun a => (k a).rows.any p := by
  rw [rows_bind, List.any_flatMap]

/-- The first payload of any expansion is the first available child head in parent order. If all
children are empty, both searches return nothing. Proof sketch. Use the head equation for flattened
lists. -/
theorem bind_first (r : Family I A) (k : A → Family J B) :
    (r.bind k).rows.head? = r.rows.findSome? fun a => (k a).rows.head? := by
  rw [rows_bind, List.head?_flatMap]

/-- For every active domain key, the row paired with its specified value occurs in the tabulation.
Absent keys impose no obligation. Proof sketch. Use the key with its membership proof as the witness
in the mapped list. -/
theorem mem_tabulate (d : Weighted.Domain I) (f : ∀ i, i ∈ d.ids → A)
    (i : I) (h : i ∈ d.ids) :
    Occurrence.mk i (f i h) ∈ (tabulate d f).occurrences :=
  List.mem_map.mpr ⟨⟨i,h⟩, List.mem_attach _ _,rfl⟩

/-- For all inputs, the union IDs are all left-tagged keys followed by all right-tagged keys. Proof
sketch. Project keys through both maps and append. -/
theorem ids_unionAll (r : Family I A) (s : Family J A) :
    (r.unionAll s).domain.ids = r.domain.ids.map Sum.inl ++ s.domain.ids.map Sum.inr := by
  simp [unionAll,domain,Function.comp_def]

/-- If two parent lists agree as bags and both child functions give equal bags for every payload,
their expansions agree as bags. Proof sketch. Permute parents first, then append the child
permutations by induction. -/
theorem bind_congr {I' J' : Type} {r : Family I A} {s : Family I' A} (h : r.SameBag s)
    {k : A → Family J B} {g : A → Family J' B} (hg : ∀ a, (k a).SameBag (g a)) :
    (r.bind k).SameBag (s.bind g) := by
  simp only [SameBag, rows_bind]
  refine (List.Perm.flatMap_right _ h).trans ?_
  generalize s.rows = xs
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact List.Perm.append (hg a) ih

end Belay.Relational.Family
