module

public import Belay.Sqlite.Model.Bags.Bag
public import Belay.Sqlite.Model.Bags.Canonical
public import Belay.Sqlite.Model.Bags.Ranked
public import Belay.Sqlite.Model.Bags.Window
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Bags.RankLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.Canonical
import all Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Window

public section

set_option doc.verso true

/-! Laws for stable sorting, canonical sampling, and sample-based bag equality. -/

namespace Belay.Sqlite.Model.Bags

variable {α : Type}

namespace Bag

/-- For each sort order {lit}`o` and list {lit}`l`: the sample of the bag of {lit}`l` is the sort of {lit}`l`. -/
@[simp] theorem sample_ofList (o : SortOrder α) (l : List α) :
    (ofList l).sample o = stableSort o.le l := by rfl

end Bag

end Belay.Sqlite.Model.Bags

namespace Belay.Sqlite.Model.Resolved

/-- For every order that holds between any two items, inserting an item puts it at the end of the list. Proof
sketch: induction on the list; each leading item is at most the new item. -/
theorem insertStable_of_total {α : Type} (le : α → α → Bool) (always : ∀ a b, le a b = true) (item : α) :
    ∀ items : List α, Bags.insertStable le item items = items ++ [item]
  | [] => by rfl
  | head :: tail => by simp [Bags.insertStable, always, insertStable_of_total le always item tail]

/-- For every order that holds between any two items, the stable sort keeps the list as it is. Proof sketch:
each step of the fold appends the next item ({name}`insertStable_of_total`). -/
theorem stableSort_of_total {α : Type} (le : α → α → Bool) (always : ∀ a b, le a b = true) (items : List α) :
    Bags.stableSort le items = items := by
  have step : ∀ (sorted items : List α), items.foldl (fun sorted item => Bags.insertStable le item sorted) sorted =
      sorted ++ items := by
    intro sorted items
    induction items generalizing sorted with
    | nil => simp
    | cons head tail ih => rw [List.foldl_cons, insertStable_of_total le always, ih, List.append_assoc,
        List.singleton_append]
  simpa [Bags.stableSort] using step [] items

end Belay.Sqlite.Model.Resolved

namespace Belay.Sqlite.Model

/-- For every map, comparisons and predicate: if the comparison {lit}`after` of the mapped items equals
the comparison {lit}`before` of the old items for all items with the predicate, then inserting a mapped
item that has the predicate into a mapped list of items with the predicate is the mapped insertion
({name}`Bags.insertStable`). In plain words, mapping commutes with stable insertion when the comparisons
agree. Proof sketch: induction on the list; each comparison takes the same branch. -/
theorem insertStable_map {α β : Type} (predicate : α → Prop)
    (map : α → β) (before : α → α → Bool) (after : β → β → Bool)
    (same : ∀ a, predicate a → ∀ b, predicate b → after (map a) (map b) = before a b)
    (item : α) (itemOk : predicate item) (items : List α)
    (itemsOk : ∀ entry ∈ items, predicate entry) :
    Bags.insertStable after (map item) (items.map map) = (Bags.insertStable before item items).map map := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, Bags.insertStable]
    rw [same head (itemsOk head (by simp)) item itemOk]
    split
    · simp only [List.map_cons]
      rw [ih (fun entry member => itemsOk entry (by simp [member]))]
    · rfl

/-- For every map, comparisons and predicate: if the comparison of the mapped items equals the comparison
of the old items for all items with the predicate, then the stable sort ({name}`Bags.stableSort`) of the mapped
list of items with the predicate is the mapped stable sort. In plain words, sorting and mapping commute
when the map keeps the order. No order of the supplied list is assumed. Proof sketch: stable insertion keeps
the predicate by its permutation law ({name}`Bags.insertStable_perm`), so induction on the fold transports every
step by {name}`insertStable_map`. -/
theorem stableSort_map {α β : Type} (predicate : α → Prop)
    (map : α → β) (before : α → α → Bool) (after : β → β → Bool)
    (same : ∀ a, predicate a → ∀ b, predicate b → after (map a) (map b) = before a b)
    (items : List α) (itemsOk : ∀ item ∈ items, predicate item) :
    Bags.stableSort after (items.map map) = (Bags.stableSort before items).map map := by
  have fold : ∀ (remaining sorted : List α),
      (∀ item ∈ remaining, predicate item) → (∀ item ∈ sorted, predicate item) →
      (remaining.map map).foldl (fun rows row => Bags.insertStable after row rows) (sorted.map map) =
        (remaining.foldl (fun rows row => Bags.insertStable before row rows) sorted).map map := by
    intro remaining
    induction remaining with
    | nil => intro sorted _ _; rfl
    | cons head tail ih =>
      intro sorted remainingOk sortedOk
      simp only [List.map_cons, List.foldl_cons]
      rw [insertStable_map predicate map before after same head (remainingOk head (by simp)) sorted sortedOk]
      apply ih _ (fun item member => remainingOk item (by simp [member]))
      intro item member
      rcases List.mem_cons.mp ((Bags.insertStable_perm before head sorted).mem_iff.mp member) with equal | old
      · subst item; exact remainingOk head (by simp)
      · exact sortedOk item old
  exact fold items [] itemsOk (by simp)

end Belay.Sqlite.Model

/-! Laws for flat-mapping and traversing bags. -/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β : Type}

/-- For each function {lit}`f` and list {lit}`l`: {name}`flatMap` of the bag of {lit}`l` is the
union of the bags that {lit}`f` gives for the rows of {lit}`l`, in list order.
Proof sketch: the quotient lift on a list representative is the fold by definition. -/
@[simp] theorem flatMap_ofList (f : α → Bag β) (l : List α) :
    (ofList l).flatMap f = (l.map f).foldr (· ++ ·) (ofList []) := by rfl

/-- For each function {lit}`g` from rows to lists and each list {lit}`l`: {name}`flatMap` of the
bags of {lit}`g` over the bag of {lit}`l` is the bag of the list {lit}`l.flatMap g`.
Proof sketch: induction on {lit}`l`; the union of the bags of two lists is the bag of their
concatenation. -/
theorem flatMap_ofList_ofList (g : α → List β) (l : List α) :
    (ofList l).flatMap (fun a => ofList (g a)) = ofList (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [flatMap_ofList, List.map_cons, List.foldr_cons, List.flatMap_cons] at ih ⊢
    rw [ih, ofList_append]

/-- For all bags {lit}`b` and {lit}`c`: the product of {lit}`b` and {lit}`c` is {name}`flatMap` over
{lit}`b` of the pairs of each row with the rows of {lit}`c`. A join is a {name}`flatMap`.
Proof sketch: on the bags of two lists, {name}`flatMap_ofList_ofList`. -/
theorem product_eq_flatMap (b : Bag α) (c : Bag β) :
    b.product c = b.flatMap fun a => c.map (a, ·) := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => exact (flatMap_ofList_ofList (fun a => m.map (a, ·)) l).symm

/-- For each {lit}`f`, list {lit}`l` and list {lit}`outs`: {lit}`l.mapM f` permits {lit}`outs` if
and only if a list of pairs has the first parts {lit}`l`, the second parts {lit}`outs`, and {lit}`f`
permits the second part of each pair for its first part.
Proof sketch: induction on {lit}`l`, with {name}`List.mapM_cons`. -/
theorem mapM_apply (f : α → ND β) (l : List α) (outs : List β) :
    l.mapM f outs ↔ ∃ ps : List (α × β), ps.map Prod.fst = l ∧ ps.map Prod.snd = outs ∧
      ∀ p ∈ ps, f p.1 p.2 := by
  induction l generalizing outs with
  | nil =>
    simp only [List.mapM_nil, ND.pure_apply, List.map_eq_nil_iff]
    exact ⟨fun h => ⟨[], rfl, h ▸ rfl, by simp⟩, fun ⟨ps, h₁, h₂, _⟩ => by subst h₁; exact h₂.symm⟩
  | cons a l ih =>
    simp only [List.mapM_cons, ND.bind_apply, ND.pure_apply, ih]
    constructor
    · rintro ⟨b, hb, _, ⟨ps, rfl, rfl, hps⟩, rfl⟩
      exact ⟨(a, b) :: ps, rfl, rfl, by simpa [hb] using hps⟩
    · rintro ⟨_ | ⟨⟨a', b⟩, ps⟩, h₁, rfl, hps⟩
      · cases h₁
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h₁
        exact ⟨b, hps _ (List.mem_cons_self ..), _, ⟨ps, rfl, rfl,
          fun p hp => hps p (List.mem_cons_of_mem _ hp)⟩, rfl⟩

/-- For each {lit}`f` and list {lit}`l`: {name}`traverse` of the bag of {lit}`l` permits the bags of
the lists that {lit}`l.mapM f` permits, and no other bag. So the choices of a bag are the choices of
any list of it, in list order.
Proof sketch: a bag of pairs has a list whose first parts are a permutation of {lit}`l`; a
permutation of that list has the first parts {lit}`l` ({name}`exists_perm_of_perm_map`), and its
second parts are a list of the result ({name}`mapM_apply`). Conversely, the pairs of
{name}`mapM_apply` give the bag of pairs. -/
theorem traverse_ofList (f : α → ND β) (l : List α) :
    (ofList l).traverse f = ofList <$> l.mapM f := by
  refine ND.ext fun out => ⟨?_, ?_⟩
  · rintro ⟨pairs, hfst, rfl, hall⟩
    obtain ⟨lp, rfl⟩ := exists_ofList pairs
    obtain ⟨lp', p, e⟩ := exists_perm_of_perm_map Prod.fst (ofList_eq_iff.mp hfst)
    refine ⟨lp'.map Prod.snd, (mapM_apply f l _).mpr ⟨lp', e, rfl, fun q hq =>
      hall q (p.mem_iff.mp hq)⟩, ?_⟩
    exact ofList_eq_iff.mpr (p.map Prod.snd).symm
  · rintro ⟨outs, hm, rfl⟩
    obtain ⟨ps, h₁, h₂, hps⟩ := (mapM_apply f l outs).mp hm
    exact ⟨ofList ps, by simp [h₁], by simp [h₂], hps⟩

/-- For each {lit}`f` and all lists {lit}`l` and {lit}`outs`: if {lit}`l.mapM f` permits
{lit}`outs`, then {name}`traverse` of the bag of {lit}`l` permits the bag of {lit}`outs`. The choice
of each row in list order gives a permitted result.
Proof sketch: after the rewrite with {name}`traverse_ofList`, the list {lit}`outs` itself is the
witness of the permitted bag. -/
theorem traverse_sample (f : α → ND β) {l : List α} {outs : List β} (h : l.mapM f outs) :
    (ofList l).traverse f (ofList outs) := by
  rw [traverse_ofList]
  exact ⟨outs, h, rfl⟩

end Bag

/-! Order and certainty laws for nondeterministic computations. -/

namespace ND
variable {α β : Type}

/-- For each {lit}`a`: {lit}`pure a` is certain. -/
theorem certain_pure (a : α) : Certain (pure a : ND α) := ⟨a, rfl⟩

/-- For each {lit}`m`: {lit}`m` is certain if and only if there is a result {lit}`a` such that
{lit}`m` permits {lit}`a` and each result that {lit}`m` permits is {lit}`a`.
Proof sketch: by {name}`ND.ext`, two result sets with the same results are equal. -/
theorem certain_iff (m : ND α) : Certain m ↔ ∃ a, m a ∧ ∀ b, m b → b = a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl, fun _ h => h⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, ext fun b => ⟨hb b, fun e => e ▸ ha⟩⟩

/-- For each {lit}`m` and {lit}`f`: if {lit}`m` is certain and {lit}`f a` is certain for each result
{lit}`a` of {lit}`m`, then {lit}`m >>= f` is certain.
Proof sketch: {lit}`pure a >>= f` is {lit}`f a`. -/
theorem certain_bind {m : ND α} {f : α → ND β} (hm : Certain m)
    (hf : ∀ a, m a → Certain (f a)) : Certain (m >>= f) := by
  obtain ⟨a, rfl⟩ := hm
  rw [pure_bind]
  exact hf a rfl

/-- For all {lit}`m₁` and {lit}`m₂`: {lit}`m₁ ≤ m₂` if and only if {lit}`m₂` permits each result
that {lit}`m₁` permits. -/
theorem le_iff (m₁ m₂ : ND α) : m₁ ≤ m₂ ↔ ∀ a, m₁ a → m₂ a := by rfl

/-- For each computation {lit}`m`: {lit}`m ≤ m`, that is, {lit}`m` permits each result that it
permits. -/
theorem le_refl (m : ND α) : m ≤ m := fun _ h => h

/-- For all computations {lit}`m₁`, {lit}`m₂` and {lit}`m₃`: if {lit}`m₂` permits each result that
{lit}`m₁` permits, and {lit}`m₃` permits each result that {lit}`m₂` permits, then {lit}`m₃` permits
each result that {lit}`m₁` permits. -/
theorem le_trans {m₁ m₂ m₃ : ND α} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃) : m₁ ≤ m₃ :=
  fun a h => h₂ a (h₁ a h)

/-- For all computations {lit}`m₁` and {lit}`m₂`: if each of them permits each result that the
other permits, then they are equal, that is, they permit the same results. -/
theorem le_antisymm {m₁ m₂ : ND α} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₁) : m₁ = m₂ :=
  ext fun a => ⟨h₁ a, h₂ a⟩

/-- For all {lit}`m₁`, {lit}`m₂`, {lit}`f₁` and {lit}`f₂`: if {lit}`m₁ ≤ m₂` and {lit}`f₁ a ≤ f₂ a`
for each {lit}`a`, then {lit}`m₁ >>= f₁ ≤ m₂ >>= f₂`. A composition of steps that each permit fewer
results permits fewer results.
Proof sketch: a result of {lit}`m₁ >>= f₁` comes from a result {lit}`a` of {lit}`m₁` and a result of
{lit}`f₁ a`; the inclusions move both to {lit}`m₂` and {lit}`f₂ a`. -/
theorem bind_mono {m₁ m₂ : ND α} {f₁ f₂ : α → ND β} (hm : m₁ ≤ m₂) (hf : ∀ a, f₁ a ≤ f₂ a) :
    m₁ >>= f₁ ≤ m₂ >>= f₂ :=
  fun _ ⟨a, ha, hb⟩ => ⟨a, hm a ha, hf a _ hb⟩

/-- For all {lit}`m`, {lit}`f`, {lit}`a` and {lit}`b`: if {lit}`m` permits {lit}`a` and {lit}`f a`
permits {lit}`b`, then {lit}`m >>= f` permits {lit}`b`. A result of each step gives a result of the
composition. -/
theorem bind_of_apply {m : ND α} {f : α → ND β} {a : α} {b : β} (ha : m a) (hb : f a b) :
    (m >>= f) b :=
  ⟨a, ha, hb⟩

end ND

/-! A projection of unordered rows without a window cut. -/

namespace Ranked

/-- For every list and projection, when every comparison holds, the whole window
gives exactly the canonical ranking of one bag of projected rows. Proof sketch:
the sort keeps the input order. A nonempty input forms one tie group, and taking
the entire group gives just its bag. Both empty rankings normalize to the same list. -/
theorem unordered_results {α β : Type} [DecidableEq β] [DecidableEq (Bag β)]
    (le : α → α → Bool) (always : ∀ a b, le a b = true) (project : α → β) (rows : List α) :
    (windowResults 0 none ((rankLists le rows).map (·.map project))).map canon =
      [canon [Bag.ofList (rows.map project)]] := by
  rw [rankLists, Resolved.stableSort_of_total _ always]
  by_cases empty : rows = []
  · rw [empty]
    rfl
  · have one : tieGroups (ties le) rows = [rows] := by
      simpa [tieGroups] using tieGroups_append (ties le) [] _ empty
        (fun _ _ _ _ => by simp [ties, always]) (by simp)
    have whole := Bag.subBagsOf_length (rows.map project)
    rw [one]
    rw [List.length_map] at whole
    simp [windowResults, empty, whole]

/-!
# The tie groups of a sorted list are apart

The tie groups of a list are not empty, and their rows are the rows of the list. For a sorted
list, no two groups share a row: each row is in the group of the rows that tie it. So a group is
known by any of its arrangements, and a list of arrangements can name the group of each entry
by a permutation test. The ranking of the rows of a list does not depend on their order
({lit}`rankLists_perm`).
-/

variable {α : Type}

/-- For each {lit}`tie` and list {lit}`l`: no tie group of {lit}`l` is empty.
Proof sketch: induction on {lit}`l`; each case of {name}`tieGroups` puts the first row into the
first group or into a new group of one row. -/
theorem tieGroups_ne_nil (tie : α → α → Bool) : ∀ (l : List α), ∀ g ∈ tieGroups tie l, g ≠ []
  | [] => by simp [tieGroups]
  | x :: xs => by
    have ih := tieGroups_ne_nil tie xs
    unfold tieGroups
    split
    · rename_i y g gs h
      rw [h] at ih
      split
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · simp
        · exact ih g' (List.mem_cons_of_mem _ hg')
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · simp
        · exact ih g' hg'
    · rename_i gs h
      rw [h] at ih
      exact absurd rfl (ih [] (List.mem_cons_self ..))
    · intro g' hg'
      simp_all

/-- For each {lit}`tie`, list {lit}`l`, tie group {lit}`g` of {lit}`l` and row {lit}`a` of
{lit}`g`: {lit}`a` is a row of {lit}`l`.
Proof sketch: the groups, concatenated, are {lit}`l` ({name}`flatten_tieGroups`). -/
theorem mem_of_mem_tieGroups (tie : α → α → Bool) {l : List α} {g : List α}
    (hg : g ∈ tieGroups tie l) {a : α} (ha : a ∈ g) : a ∈ l := by
  rw [← flatten_tieGroups tie l]
  exact List.mem_flatten.mpr ⟨g, hg, ha⟩

variable (le : α → α → Bool)

/-- For every comparison and input list, the ranked groups are the tie groups of
the sorted rows. Proof sketch: reduce the definition of {name}`rankLists`. -/
theorem rankLists_eq (rows : List α) : rankLists le rows = tieGroups (ties le) (stableSort le rows) := by
  rfl

/-- For each total and transitive {lit}`le`, bound {lit}`n` and list {lit}`s` with at most
{lit}`n` rows that is sorted by {lit}`le`: no row is in two different positions of the tie groups
of {lit}`s`. For each two groups, the first before the second, no row of the first group is a row
of the second group. The bound {lit}`n` gives the induction.
Proof sketch: induction on {lit}`n`. The first group is the rows that tie the first row, and the
other groups are the tie groups of the rows that do not tie it ({name}`tieGroups_sorted_cons`). -/
theorem tieGroups_sorted_apart (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) :
    ∀ (n : Nat) (s : List α), s.length ≤ n → s.Pairwise (fun u v => le u v = true) →
      (tieGroups (ties le) s).Pairwise (fun g h => ∀ a ∈ g, a ∉ h)
  | _, [], _, _ => by simp [tieGroups]
  | 0, _ :: _, short, _ => absurd short (by simp)
  | n + 1, x :: xs, short, sorted => by
    have refl : ∀ u, le u u = true := fun u => by simpa using total u u
    have self : ties le x x = true := by simp [ties, refl]
    rw [tieGroups_sorted_cons le total trans x xs sorted]
    refine List.pairwise_cons.mpr ⟨fun h hh a ha hah => ?_, ?_⟩
    · have hx := (List.mem_filter.mp ha).2
      have hr := (List.mem_filter.mp (mem_of_mem_tieGroups _ hh hah)).2
      simp [hx] at hr
    · refine tieGroups_sorted_apart total trans n _ ?_
        (sorted.sublist (List.filter_sublist (p := fun v => !ties le x v)))
      simp only [List.filter_cons, self, Bool.not_true] at short ⊢
      simp only [List.length_cons] at short
      exact Nat.le_trans (List.length_filter_le _ _) (by simpa using short)

/-- For each total and transitive {lit}`le` and list {lit}`l`: the groups of {name}`rankLists` are
apart. For each two groups, the first before the second, no row of the first group is a row of
the second group.
Proof sketch: the insertion sort is sorted ({name}`stableSort_sorted`), so
{name}`tieGroups_sorted_apart` applies. -/
theorem rankLists_apart (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (l : List α) :
    (rankLists le l).Pairwise (fun g h => ∀ a ∈ g, a ∉ h) :=
  tieGroups_sorted_apart le total trans _ _ (Nat.le_refl _) (stableSort_sorted le trans total l)

/-- For each total and transitive {lit}`le` and all lists {lit}`l` and {lit}`m`: if {lit}`m` is a
permutation of {lit}`l`, then the groups of {name}`rankLists` of {lit}`m` and of {lit}`l` are equal
as bags. ORDER BY gives one ranking for each arrangement of its input.
Proof sketch: both give the one ranking of the bag ({name}`rank_ofList`), and the bags of
{lit}`m` and {lit}`l` are equal. -/
theorem rankLists_perm (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) {l m : List α}
    (p : m.Perm l) : (rankLists le m).map Bag.ofList = (rankLists le l).map Bag.ofList := by
  have hm := rank_ofList le total trans m
  rw [Bag.ofList_eq_iff.mpr p, rank_ofList le total trans l] at hm
  exact ((ND.pure_apply _ _).mp (hm ▸ rfl : (pure _ : ND (Ranked α)) _)).symm

end Ranked

end Belay.Sqlite.Model.Bags
