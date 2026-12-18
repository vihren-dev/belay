module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.GroupPartitionLaws
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Expressions.InProbeLaws
import all Belay.Sqlite.Model.Query.Eval.AggregateRulesLaws
import all Belay.Sqlite.Model.Query.Eval.GroupPartitionLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty

public section

set_option doc.verso true

/-!
# Entries keyed by a part of each item

The certificate of a group keys its choices by a call or by a position
({lit}`GroupCertificate`), and its readers select one choice for each call or position.
{lit}`keyedEntries key entry items` turns the list into the keyed entries, and
{lit}`lookup_keyedEntries` reads each entry back when the keys are distinct. The other lemmas
give the distinct keys of the calls ({lit}`nodup_eraseDups`) and of the positions.
-/

namespace Belay.Sqlite.Model.Resolved

variable {α K V β : Type}

/-- The entries of the items of {lit}`items` that have an entry: the key {lit}`key item` with the
value {lit}`entry item`, in list order. An item whose entry is
{lean}`(none : Option Nat)` has no entry. -/
def keyedEntries (key : α → K) (entry : α → Option V) (items : List α) : List (K × V) :=
  items.filterMap fun item => (entry item).map (key item, ·)

/-- For all functions {lit}`key` and {lit}`entry`, list {lit}`items`, key {lit}`k` and value
{lit}`v`: the pair of {lit}`k` and {lit}`v` is an entry of the items if and only if an item of
{lit}`items` has the key {lit}`k` and the entry {lit}`v`.
Proof sketch: the membership in {name}`List.filterMap` and the image of an option. -/
theorem mem_keyedEntries {key : α → K} {entry : α → Option V} {items : List α} {k : K} {v : V} :
    (k, v) ∈ keyedEntries key entry items ↔ ∃ item ∈ items, key item = k ∧ entry item = some v := by
  simp only [keyedEntries, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨item, member, v', e, rfl, rfl⟩
    exact ⟨item, member, rfl, e⟩
  · rintro ⟨item, member, rfl, e⟩
    exact ⟨item, member, v, e, rfl, rfl⟩

/-- For all functions {lit}`key` and {lit}`entry`, list {lit}`items` and key {lit}`k` that no item
of {lit}`items` has: the entries have no value for {lit}`k`.
Proof sketch: each entry has the key of an item, and no item has {lit}`k`, so no entry matches. -/
theorem lookup_keyedEntries_none [BEq K] [LawfulBEq K] {key : α → K} {entry : α → Option V}
    {items : List α} {k : K} (absent : k ∉ items.map key) :
    (keyedEntries key entry items).lookup k = none := by
  rw [List.lookup_eq_none_iff]
  rintro ⟨k', v⟩ member
  obtain ⟨item, itemMember, rfl, _⟩ := mem_keyedEntries.mp member
  have differ : k ≠ key item := fun e => absent (by rw [e]; exact List.mem_map_of_mem itemMember)
  simpa [bne_iff_ne] using differ

/-- For all functions {lit}`key` and {lit}`entry` and each list {lit}`items` whose keys are
distinct, and each item of {lit}`items`: the value of its key in the entries is its entry, or no
value when its entry is {lean}`(none : Option Nat)`. Other proofs use it to read a choice of a
certificate back. Proof sketch: induction on {lit}`items`; the first item has the only entry of
its key, and the key of each later item differs from the first key. -/
theorem lookup_keyedEntries [BEq K] [LawfulBEq K] {key : α → K} {entry : α → Option V} :
    ∀ {items : List α}, (items.map key).Nodup → ∀ {item : α}, item ∈ items →
      (keyedEntries key entry items).lookup (key item) = entry item
  | [], _, _, member => nomatch member
  | first :: rest, nodup, item, member => by
    rw [List.map_cons, List.nodup_cons] at nodup
    have later : ∀ {other}, other ∈ rest → key other ≠ key first :=
      fun m e => nodup.1 (e ▸ List.mem_map_of_mem m)
    rcases List.mem_cons.mp member with rfl | m
    · simp only [keyedEntries, List.filterMap_cons]
      cases e : entry item with
      | none => exact lookup_keyedEntries_none nodup.1
      | some v => simp
    · have tail := lookup_keyedEntries (entry := entry) nodup.2 m
      have skip : (key item == key first) = false := by simpa using later m
      simp only [keyedEntries, List.filterMap_cons] at tail ⊢
      cases entry first with
      | none => exact tail
      | some v => simpa [List.lookup_cons, skip] using tail

/-- For each list {lit}`keys`, key {lit}`k` of the list and function {lit}`f`: the value of
{lit}`k` in the pairs of each key with its value under {lit}`f` is {lit}`f k`. The keys need not
be distinct.
Proof sketch: induction on the keys; the first key that is equal to {lit}`k` gives {lit}`f` of
it. -/
theorem lookup_zip_map [BEq K] [LawfulBEq K] (f : K → V) :
    ∀ {keys : List K} {k : K}, k ∈ keys → (keys.zip (keys.map f)).lookup k = some (f k)
  | [], _, member => nomatch member
  | first :: rest, k, member => by
    by_cases e : k = first
    · subst e
      simp
    · have m : k ∈ rest := (List.mem_cons.mp member).resolve_left e
      have skip : (k == first) = false := by simpa using e
      simp only [List.zip_cons_cons, List.map_cons, List.lookup_cons, skip]
      exact lookup_zip_map f m

/-- For each list {lit}`l`: the list without duplicates ({name}`List.eraseDups`) has no value
twice. Proof sketch: induction on the length; the first value stays, and the rest of the list is
the rest without that value. -/
theorem nodup_eraseDups [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  | first :: rest => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun member => ?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at member
    simp at member
termination_by l => l.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ rest)

/-- For each list of pairs {lit}`l`, key {lit}`k` and value {lit}`v` such that the lookup of
{lit}`k` in {lit}`l` gives {lit}`v`: the pair of {lit}`k` and {lit}`v` is a member of {lit}`l`.
Proof sketch: {name}`List.lookup_eq_some_iff` gives an entry of {lit}`l` whose key is equal to
{lit}`k` and whose value is {lit}`v`. -/
theorem mem_of_lookup_eq_some [BEq K] [LawfulBEq K] {l : List (K × V)} {k : K} {v : V}
    (found : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  simp

/-- For each list {lit}`xs`, item {lit}`x` and position {lit}`i` such that the pair of {lit}`x`
and {lit}`i` is a member of the items with their positions ({name}`List.zipIdx`): the item of
{lit}`xs` at {lit}`i` is {lit}`x`.
Proof sketch: {name}`List.mem_zipIdx'` gives the bound and the item at the position. -/
theorem getElem?_of_mem_zipIdx {xs : List α} {x : α} {i : Nat} (member : (x, i) ∈ xs.zipIdx) :
    xs[i]? = some x := by
  obtain ⟨lt, e⟩ := List.mem_zipIdx' member
  rw [List.getElem?_eq_getElem lt, e]

/-! A group has separate rows for its result columns, sort expressions and HAVING condition. -/

open Belay.Sqlite.Model.Bags

/-- The values that a reader permits on a bag of rows: the value of {lit}`read` on a row of the
bag, or on the row {lit}`empty` when the bag has no row. -/
def readerMeaning (empty : α) (read : α → β) (bag : Bag α) : ND β :=
  fun value => (∃ row ∈ bag, value = read row) ∨ ((∀ row, row ∉ bag) ∧ value = read empty)

/-- The row {lit}`fallback rows` is a row of {lit}`rows`, or {lit}`rows` is empty and the row is
{lit}`empty`, for each list {lit}`rows`. -/
def FallbackInRows (fallback : List α → α) (empty : α) : Prop :=
  ∀ rows, fallback rows ∈ rows ∨ (rows = [] ∧ fallback rows = empty)

/-- The choice of a result column: the choice of an aggregate column, and the row of a scalar
column. Each column reads only its part. -/
abbrev ColumnChoice := CallChoice × Option (List Value)

/-- The sort values of a group: the value of each {lit}`ORDER BY` term in {lit}`values`, or for a
term that names a result column the value of that column in {lit}`output`. -/
def Query.sortValues (query : Query) (output values : List Value) : List Value :=
  List.zipWith (fun (term : SortTerm × Nat) value => match term.1.key with
    | .expression _ => value
    | .output position => output.getD position .null) query.orderBy.zipIdx values

/-- The result of the readers of a group: the record of the result row {lit}`output` with its
sort values, when {lit}`keep` is true, else {lean}`(none : Option Record)`. -/
def Query.readersOutcome (query : Query) (parts : (List Value × List Value) × Bool) :
    Option Record :=
  if parts.2 then some (parts.1.1, query.sortValues parts.1.1 parts.1.2) else none

/-- The record of a group with the certificate {lit}`choice`: its record
({name}`Query.groupRecord`) when {lit}`HAVING` keeps the group ({name}`Query.keepsGroup`), else
{lean}`(none : Option Record)`. -/
def Query.groupOutcome (context : EvalContext) (query : Query) (group : GroupRows)
    (choice : GroupCertificate) : Option Record :=
  if query.keepsGroup context group choice then some (query.groupRecord context group choice)
  else none

/-- The call entry of a result column with its choice: the call part for an aggregate column. -/
def columnCallEntry : (Output × Nat) × ColumnChoice → Option CallChoice
  | ((.aggregate _, _), choice) => some choice.1
  | ((.scalar _, _), _) => none

/-- The row entry of a result column with its choice: the row part for a scalar column. -/
def columnRowEntry : (Output × Nat) × ColumnChoice → Option (List Value)
  | ((.scalar _, _), choice) => choice.2
  | ((.aggregate _, _), _) => none

/-- The row entry of an {lit}`ORDER BY` term with its choice: the row for an expression key. -/
def termRowEntry : (SortTerm × Nat) × Option (List Value) → Option (List Value)
  | (({ key := .expression _, .. }, _), row) => row
  | (({ key := .output _, .. }, _), _) => none

/-- For each context, query and function {lit}`value` of the calls: the context of the readers
for the values of the calls of {name}`Query.groupCalls` under {lit}`value` is the context with
the value of each call of {lit}`Query.aggregates` under {lit}`value`. Proof sketch: each call of
the query is a call of {name}`Query.groupCalls` ({name}`List.mem_eraseDups`), and the lookup of
a key in the pairs of the keys with their values gives its value ({name}`lookup_zip_map`). -/
theorem readersContext_map (context : EvalContext) (query : Query) (value : Aggregate → Value) :
    query.readersContext context (query.groupCalls.map value) =
      { context with aggregates := query.aggregates.map value } := by
  unfold Query.readersContext
  congr 1
  refine List.map_congr_left fun call member => ?_
  have inCalls : call ∈ query.groupCalls := List.mem_eraseDups.mpr member
  rw [lookup_zip_map value inCalls]
  rfl

/-- For each list of rows: its first row is a row of the list, or the list is empty and the row
is the empty row.
Proof sketch: by cases on the rows. -/
theorem headD_inRows : FallbackInRows (fun rows : GroupRows => rows.headD []) [] := by
  intro rows
  cases rows <;> simp

/-- For each context and query: the row of the evaluator for a group ({name}`Query.groupRow`) is
a row of the group, or the group is empty and the row is the empty row. Proof sketch: the
deciding row is a row that {name}`List.find?` gives, the last row or the first row. -/
theorem groupRow_inRows (context : EvalContext) (query : Query) :
    FallbackInRows (query.groupRow context) [] := by
  intro rows
  have last : rows.getLastD [] ∈ rows ∨ (rows = [] ∧ rows.getLastD [] = []) := by
    rcases List.eq_nil_or_concat rows with rfl | ⟨init, row, rfl⟩ <;> simp
  unfold Query.groupRow
  split
  · unfold Aggregate.decidingRow
    split
    all_goals try dsimp only
    all_goals first
      | exact headD_inRows rows
      | (split
         · exact last
         · cases found : List.find? _ rows with
           | none => exact headD_inRows rows
           | some row => exact .inl (List.mem_of_find?_eq_some found))
  · exact headD_inRows rows

/-- For each context, query and position: the row of the evaluator for the scalar result column
at the position ({name}`Query.columnFallback`) is a row of the group, or the group is empty and
the row is the empty row.
Proof sketch: the fallback is the first row or the row of the group, and each is in the rows. -/
theorem columnFallback_inRows (context : EvalContext) (query : Query) (index : Nat) :
    FallbackInRows (query.columnFallback context index) [] := by
  intro rows
  unfold Query.columnFallback
  split
  · exact headD_inRows rows
  · exact groupRow_inRows context query rows

/-! The evaluator groups represent the partition of the input bag. Each group has a unique key. -/

/-- For each context, list of grouping terms and two rows: the rows are the same for the terms
({name}`sameGroup`) exactly when the values of each term in the two rows compare as equal under
the collation of the term.
Proof sketch: induction on the terms. -/
theorem sameGroup_iff (context : EvalContext) (terms : List (Expr × Collation))
    (first second : List Value) : sameGroup context terms first second = true ↔
      ∀ term ∈ terms,
        term.2.compare (term.1.eval context first) (term.1.eval context second) = .eq := by
  induction terms with
  | nil => simp [sameGroup]
  | cons term terms ih =>
    simp only [sameGroup, List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      beq_iff_eq, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]

/-- For each context and list of grouping terms: the test {name}`sameGroup` is an equivalence.
Proof sketch: each collation compares as a total preorder ({lit}`Std.TransCmp`), so equality
under it is reflexive, symmetric and transitive for each term. -/
theorem sameGroup_equivalence (context : EvalContext) (terms : List (Expr × Collation)) :
    Equivalence fun first second => sameGroup context terms first second = true where
  refl _ := (sameGroup_iff ..).mpr fun _ _ => Std.ReflCmp.compare_self
  symm same := (sameGroup_iff ..).mpr fun term member =>
    Std.OrientedCmp.eq_symm ((sameGroup_iff ..).mp same term member)
  trans same₁ same₂ := (sameGroup_iff ..).mpr fun term member =>
    Std.TransCmp.eq_trans ((sameGroup_iff ..).mp same₁ term member)
      ((sameGroup_iff ..).mp same₂ term member)

/-- The groups that an aggregate query permits for a bag of rows: the one group of all rows
without {lit}`GROUP BY`, else the classes of the rows under {name}`sameGroup`. -/
def groupsMeaning (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    ND (Bag (Bag (List Value))) :=
  if query.groupBy.isEmpty then pure (Bag.ofList [rows])
  else pure (Bag.groupBy (sameGroup context query.groupBy) (sameGroup_equivalence ..) rows)

/-- For each context, grouping terms and list of rows: the groups of the bag of the rows under
{name}`sameGroup` are the bags of the groups of the evaluator ({name}`groups`). Proof sketch: the
groups of the evaluator are a partition of the rows ({name}`groups_partition`): each row of a
group is the same as its first row, and the first rows of two groups are not the same; so
{name}`Bags.Bag.groupBy_eq_of_partition` applies. -/
theorem groupBy_ofList_groups (context : EvalContext) (terms : List (Expr × Collation))
    (rows : List (List Value)) :
    Bag.groupBy (sameGroup context terms) (sameGroup_equivalence ..) (Bag.ofList rows) =
      Bag.ofList ((groups context terms rows).map Bag.ofList) := by
  obtain ⟨perm, formed, apart⟩ := groups_partition context terms rows
  have equivalence := sameGroup_equivalence context terms
  have toFirst : ∀ group ∈ groups context terms rows, ∃ first, group.head? = some first ∧
      ∀ row ∈ group, sameGroup context terms row first = true := by
    intro group member
    obtain ⟨first, rest, rfl, later⟩ := formed group member
    refine ⟨first, rfl, fun row inGroup => ?_⟩
    rcases List.mem_cons.mp inGroup with rfl | inRest
    · exact equivalence.refl _
    · exact later row inRest
  refine Bag.groupBy_eq_of_partition _ _ rows _ ?_ ?_ ?_ perm.symm
  · intro group member
    obtain ⟨first, rest, rfl, _⟩ := formed group member
    exact List.cons_ne_nil first rest
  · intro group member a inA b inB
    obtain ⟨first, _, same⟩ := toFirst group member
    exact equivalence.trans (same a inA) (equivalence.symm (same b inB))
  · have pairs := List.pairwise_map.mp apart
    refine List.Pairwise.imp_of_mem (fun {earlier later} inEarlier inLater heads => ?_) pairs
    intro a inA b inB
    obtain ⟨e, he, sameE⟩ := toFirst earlier inEarlier
    obtain ⟨l, hl, sameL⟩ := toFirst later inLater
    cases sameAB : sameGroup context terms a b
    · rfl
    · have lateEarly := equivalence.trans (equivalence.symm (sameL b inB))
        (equivalence.trans (equivalence.symm sameAB) (sameE a inA))
      have := heads e he l hl
      simp [this] at lateEarly

/-- For each test {lit}`same` that is reflexive and each list of groups that are not empty and are
apart ({name}`GroupsApart`): no group is in the list twice.
Proof sketch: two equal groups at two positions have the same first row, and a reflexive test
puts that row in one group with itself. -/
theorem nodup_of_groupsApart {α : Type} {same : α → α → Bool} (refl : ∀ a, same a a = true)
    {found : List (List α)} (nonempty : ∀ group ∈ found, group ≠ [])
    (apart : GroupsApart same found) : found.Nodup := by
  refine (List.pairwise_map.mp apart).imp_of_mem fun {g h} inG _ heads equal => ?_
  subst equal
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (nonempty g inG)
  simpa [refl first] using heads first rfl first rfl

/-- For each context, query and list of rows: no group of the query ({name}`queryGroups`) is in the
list of groups twice. Without {lit}`GROUP BY` the list has one group.
Proof sketch: with {lit}`GROUP BY`, the groups are formed and apart ({name}`groups_partition`),
and {name}`sameGroup` is reflexive, so {name}`nodup_of_groupsApart` applies. -/
theorem queryGroups_nodup (context : EvalContext) (query : Query) (rows : List (List Value)) :
    (queryGroups context query rows).Nodup := by
  unfold queryGroups
  split
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · obtain ⟨-, formed, apart⟩ := groups_partition context query.groupBy rows
    refine nodup_of_groupsApart (sameGroup_equivalence context query.groupBy).refl
      (fun group member => ?_) apart
    obtain ⟨first, rest, rfl, -⟩ := formed group member
    exact List.cons_ne_nil first rest

/-- For each list of distinct keys, list of values and pair of the keys with the values
({name}`List.zip`): the value of the key of the pair is the value of the pair.
Proof sketch: induction on the keys; a later key differs from the first key. -/
theorem lookup_zip_of_nodup {K V : Type} [BEq K] [LawfulBEq K] :
    ∀ {keys : List K} {values : List V}, keys.Nodup →
      ∀ p ∈ keys.zip values, (keys.zip values).lookup p.1 = some p.2
  | [], _, _, _, member | _ :: _, [], _, _, member => by simp at member
  | k :: keys, v :: values, nodup, p, member => by
    rw [List.nodup_cons] at nodup
    rcases List.mem_cons.mp member with rfl | later
    · simp
    · have inKeys : p.1 ∈ keys := (List.of_mem_zip later).1
      have differ : (p.1 == k) = false := by
        simpa using fun e : p.1 = k => nodup.1 (e ▸ inKeys)
      simp only [List.zip_cons_cons, List.lookup_cons, differ]
      exact lookup_zip_of_nodup nodup.2 p later

end Belay.Sqlite.Model.Resolved
