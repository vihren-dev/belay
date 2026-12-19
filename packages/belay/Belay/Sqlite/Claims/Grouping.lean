import Belay.Sqlite.Claims.Aggregates

set_option doc.verso true

/-! Describe a single-key partition and the rows of a grouped count in descending count order.
When a collation equates different values, any member can supply the key in the result. -/

namespace Belay.Sqlite
open Model Model.Resolved

variable {α : Type}

/-- Two rows have the same key: the values of the key function compare equal under the collation. -/
def SameKey (key : α → Value) (collation : Collation) (first second : α) : Prop :=
  collation.compare (key first) (key second) = .eq

/-- The groups {lit}`found` are a partition of the rows {lit}`rows` by a key under a collation:
- the groups one after the other are a permutation of the rows: each row is in exactly one group,
  as often as in the rows;
- each group has a first row, and each later row of the group has the same key as it
  ({name}`SameKey`);
- the first rows of two groups do not have the same key. -/
def KeyPartition (key : α → Value) (collation : Collation) (rows : List α)
    (found : List (List α)) : Prop :=
  found.flatten.Perm rows ∧
    (∀ group ∈ found, ∃ first rest, group = first :: rest ∧
      ∀ later ∈ rest, SameKey key collation later first) ∧
    (found.map List.head?).Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, ¬ SameKey key collation y x)

/-- Partition rule for one term: for every grouping term, collation and rows, the groups of the
rows by the term ({name}`groups`) in the given context are a {name}`KeyPartition` by the term's
value. Proof sketch: {name}`groups_partition`, whose test {name}`sameGroup` of one term is
{name}`SameKey`. -/
theorem keyPartition_groups {context : EvalContext} (term : Expr)
    (collation : Collation) (rows : List ResultRow) :
    KeyPartition (term.eval context) collation rows
      (groups context [(term, collation)] rows) := by
  simpa [KeyPartition, SameKey, GroupsFormed, GroupsApart, sameGroup]
    using groups_partition context [(term, collation)] rows

/-- For every partition and permutation of its groups, the permuted groups are a partition of the
same rows by the same key. Proof sketch: each condition keeps under a permutation; the condition
on first rows is symmetric ({name}`Std.OrientedCmp.eq_comm`). -/
theorem KeyPartition.perm {key : α → Value} {collation : Collation} {rows : List α}
    {found moved : List (List α)} (partition : KeyPartition key collation rows found)
    (perm : moved.Perm found) : KeyPartition key collation rows moved := by
  obtain ⟨flat, formed, apart⟩ := partition
  refine ⟨perm.flatten.trans flat, fun group member => formed group (perm.subset member), ?_⟩
  refine (perm.map List.head?).symm.pairwise apart ?_
  intro earlier later apartEL l inL e inE sameKey
  exact apartEL e inE l inL (Std.OrientedCmp.eq_comm.mp sameKey)

/-- For every partition, each of its groups has a row. Proof sketch: each group has a first row. -/
theorem KeyPartition.ne_nil {key : α → Value} {collation : Collation} {rows : List α}
    {found : List (List α)} (partition : KeyPartition key collation rows found) {group : List α}
    (member : group ∈ found) : group ≠ [] := by
  obtain ⟨first, rest, rfl, -⟩ := partition.2.1 group member
  exact List.cons_ne_nil _ _

/-- If comparison equality on the input keys implies value equality, each group of the partition
has one key value on every member. Proof sketch: each member compares equal to the first row, and
flattening the partition preserves input membership. -/
theorem KeyPartition.unique_key {key : α → Value} {collation : Collation}
    {rows : List α} {groups : List (List α)}
    (partition : KeyPartition key collation rows groups)
    (separates : ∀ a ∈ rows, ∀ b ∈ rows, SameKey key collation a b → key a = key b)
    {group : List α} (member : group ∈ groups) :
    ∃ value, ∀ row ∈ group, key row = value := by
  obtain ⟨first, rest, rfl, equal⟩ := partition.2.1 _ member
  have inside {row} (h : row ∈ first :: rest) :=
    partition.1.subset (List.mem_flatten_of_mem member h)
  refine ⟨key first, fun row h => ?_⟩
  rcases List.mem_cons.mp h with rfl | later
  · rfl
  · exact separates row (inside (List.mem_cons_of_mem _ later)) first
      (inside List.mem_cons_self) (equal row later)

variable {context : EvalContext} (source : List QuerySource)
variable (term : Expr) (collation : Collation) (names : List String)

/-- A query that groups its sources by one term. Each output row contains a member's key and the
group's row count. The largest counts come first. -/
def countQuery : Query :=
  { sources := source, filter := none, aggregate := true, groupBy := [(term, collation)],
    columns := [.scalar term, .aggregate .countRows], names,
    orderBy := [{ key := .output 1, descending := true }], offset := 0, limit := none }

variable {rows L : List ResultRow} {result : Bags.Ranked ResultRow}
variable (keyStable : term.eval { context with aggregates := [] } = term.eval context)
variable (permitted : (countQuery source term collation names).meaningOn context
  (Bags.Bag.ofList rows) result) (arranged : result.arrange L)
include keyStable permitted arranged

/-- For any sources, evaluation context, grouping term unchanged when prior
aggregate values are cleared, collation,
column names, rows, result that the meaning of the count query of the term ({name}`countQuery`)
permits on the bag of the rows in that context ({name}`Query.meaningOn`), and list {lit}`L` that
the result permits ({name}`Bags.Ranked.arrange`), there are groups {lit}`moved` such that
- they are a permutation of the groups of the rows by the term ({name}`groups`);
- some choice {lit}`pick` of one row of each group gives {lit}`L`: for each group, the term's
  value on its row and the number of its rows;
- no group has fewer rows than a later group.

Proof sketch: {name}`Query.exists_sorted_perm_of_meaningOn` gives a certificate and the sorted
records, a permutation of the records of the groups with the choices of the certificate
({name}`Query.uniqueRecords`); {name}`exists_perm_map_eq` moves the groups into the order of
{lit}`L`; the row of a column is in its group ({name}`columnRow_mem`), and the count is the size
of the group ({name}`countRows_of_perm`). -/
theorem countLists_of_meaning :
    ∃ moved : List (List ResultRow),
      moved.Perm (groups context [(term, collation)] rows) ∧
      (∃ pick : List ResultRow → ResultRow, (∀ group ∈ moved, pick group ∈ group) ∧
        L = moved.map fun group =>
          [term.eval context (pick group), .integer group.length]) ∧
      moved.Pairwise fun earlier later => later.length ≤ earlier.length := by
  obtain ⟨certificate, valid, ordered, perm, sorted, rfl⟩ :=
    Query.exists_sorted_perm_of_meaningOn rfl rfl rfl rfl permitted arranged
  have all : rows.filter (fun _ => true) = rows := List.filter_eq_self.mpr fun _ _ => rfl
  simp [Query.uniqueRecords, records, countQuery, Query.keepsGroup, filtered,
    List.filterMap_eq_map', all] at perm
  obtain ⟨moved, movedPerm, rfl⟩ := exists_perm_map_eq _ perm
  have partition := (keyPartition_groups (context := context) term collation rows).perm movedPerm
  have count g i := countRows_of_perm (context := context)
    ((BlockCertificate.arrangesGroups_of_valid valid g).2 i)
  refine ⟨moved, movedPerm, ⟨fun group => (certificate.group group).columnRow 0
    ((countQuery source term collation names).groupRow context group),
    fun group member => columnRow_mem valid group 0
      (Query.groupRow_mem _ _ (partition.ne_nil member)), ?_⟩, ?_⟩
  · simp only [List.map_map]
    refine List.map_congr_left fun group _ => ?_
    simp [Query.groupRecord, countQuery, count, Query.groupContext]
    exact congrFun keyStable _
  · rw [List.pairwise_map] at sorted
    refine sorted.imp fun {earlier later} le => ?_
    have isLE : (compare (later.length : Int) earlier.length).isLE = true := by
      simpa [Query.groupRecord, countQuery, compareSort, compareTerm,
        Collation.compare_integer, count] using le
    exact Int.ofNat_le.mp (Int.isLE_compare.mp isLE)

/-- The result of grouping by a key with the count of each group, most rows first, over the rows
{lit}`rows`: there are groups {lit}`found`, in the order of the result, such that
- they are a partition of the rows by the key ({name}`KeyPartition`);
- some choice {lit}`pick` of one row of each group gives the result: for each group, the key of
  its row and the number of its rows;
- no group has fewer rows than a later group.

Each group supplies one of its member keys. Under NOCASE, a group can contain several spellings of
one key. -/
def KeyCounts {α : Type} (key : α → Value) (collation : Collation) (rows : List α)
    (result : List ResultRow) : Prop :=
  ∃ found : List (List α), KeyPartition key collation rows found ∧
    (∃ pick : List α → α, (∀ group ∈ found, pick group ∈ group) ∧
      result = found.map fun group => [key (pick group), .integer group.length]) ∧
    found.Pairwise fun earlier later => later.length ≤ earlier.length

/-- For any sources, evaluation context, key expression, collation, column names and input rows,
assume that clearing the context's prior aggregate values preserves the key on every row.
For each ranked result of {name}`countQuery` in the meaning on the bag of the input rows,
every arrangement satisfies {name}`KeyCounts` for that key, collation and input.
Proof sketch: {name}`countLists_of_meaning` gives the chosen keys, counts and order.
{name}`keyPartition_groups` identifies the partition. -/
theorem keyCounts_of_meaning :
    KeyCounts (term.eval context) collation rows L := by
  obtain ⟨moved, perm, chosen, sorted⟩ :=
    countLists_of_meaning source term collation names keyStable permitted arranged
  exact ⟨moved, (keyPartition_groups term collation rows).perm perm, chosen, sorted⟩

end Belay.Sqlite

/-! Describe the grouped counts that exceed a HAVING threshold. Each retained group supplies
one member key and the number of its rows. -/

namespace Belay.Sqlite
open Model Model.Resolved
/-- For every context of a group whose first aggregate value is the integer {lit}`count`, every
row and threshold, the condition {lit}`count(*) > threshold` is true exactly when {lit}`count` is
more than the threshold. Proof sketch: the comparison of two integers without affinity is the
order of the integers ({name}`Collation.compare_integer`). -/
theorem countCondition_truthy (context : EvalContext) (row : List Value) (count threshold : Int)
    (first : context.aggregates.getD 0 .null = .integer count) :
    truthy ((Expr.compare .gt none (.aggregateValue 0) (.literal (.integer threshold))).eval
      context row) =
      decide (threshold < count) := by
  have value : (Expr.aggregateValue 0).eval context row = .integer count := first
  rw [Expr.eval_compare, value, Expr.eval_literal]
  simp only [comparisonOperands, Comparison.apply, Collation.compare_integer, Comparison.holds,
    truthy]
  by_cases above : threshold < count <;> simp [above, Value.isNull, truth, Int.compare_eq_gt]

/-- A query that groups its sources by a column under a collation. The output contains a member
key and the row count for each group whose count exceeds the threshold. -/
def havingQuery (source : List QuerySource) (index : Nat) (collation : Collation)
    (names : List String) (threshold : Int) : Query :=
  { countQuery source (.column index) collation names with
    orderBy := [], aggregates := [.countRows],
    having := some (.compare .gt none (.aggregateValue 0) (.literal (.integer threshold))) }

/-- The result of a grouping by a key that keeps the groups of more than {lit}`threshold` rows,
over the rows {lit}`rows`: there are groups {lit}`all`, a partition of the rows by the key
({name}`KeyPartition`), and some choice {lit}`pick` of one row of each group, such that the result
is a permutation of the key of the picked row and the number of rows of each group of {lit}`all`
that has more than {lit}`threshold` rows, in the order of {lit}`all`. A group of at most
{lit}`threshold` rows gives no row. -/
def KeptCounts {α : Type} (key : α → Value) (collation : Collation) (threshold : Int)
    (rows : List α) (result : List ResultRow) : Prop :=
  ∃ all : List (List α), KeyPartition key collation rows all ∧
    ∃ pick : List α → α, (∀ group ∈ all, pick group ∈ group) ∧
      result.Perm (all.filterMap fun group => if threshold < group.length then
        some [key (pick group), .integer group.length] else none)

variable {context : EvalContext} (source : List QuerySource) (index : Nat)
variable (collation : Collation) (names : List String) (threshold : Int)
variable {rows L : List ResultRow} {result : Bags.Ranked ResultRow}
variable (permitted : (havingQuery source index collation names threshold).meaningOn
  context (Bags.Bag.ofList rows) result) (arranged : result.arrange L)
include permitted arranged

/-- For each arrangement of a permitted result of {name}`havingQuery`, some choice of a row from
each group gives that arrangement up to permutation. Groups above the threshold supply their
chosen key and size. Other groups supply no row. Proof sketch: {name}`groupedLists_of_meaning`
supplies the grouped records. The condition and output both read the size of the group. -/
theorem keptLists_of_meaning :
    ∃ pick : List ResultRow → ResultRow, (∀ group ∈ groups
        context [(.column index, collation)] rows, pick group ∈ group) ∧
      L.Perm ((groups context [(.column index, collation)] rows).filterMap
        fun group => if threshold < group.length then
          some [(pick group).getD index .null, .integer group.length] else none) := by
  obtain ⟨certificate, valid, perm⟩ :=
    groupedLists_of_meaning rfl rfl rfl rfl rfl rfl rfl permitted arranged
  refine ⟨fun group => (certificate.group group).columnRow 0
    ((havingQuery source index collation names threshold).groupRow context group),
    fun group member => columnRow_mem valid group 0 (Query.groupRow_mem _ _
      ((keyPartition_groups (context := context) _ collation rows).ne_nil member)),
    perm.trans (.of_eq ?_)⟩
  apply congrArg (fun choose => List.filterMap choose _)
  funext group
  have choices := BlockCertificate.arrangesGroups_of_valid valid group
  have keeps : (havingQuery source index collation names threshold).keepsGroup
      context group (certificate.group group) =
      decide (threshold < group.length) := by
    simp only [Query.keepsGroup, havingQuery, Option.all_some]
    exact countCondition_truthy _ _ group.length threshold
      (by simp [Query.groupContext, countRows_of_perm (choices.1 _)])
  rw [keeps]
  by_cases above : threshold < group.length
  · simp [above, Query.groupRecord, havingQuery, countQuery, countRows_of_perm (choices.2 1)]
    rfl
  · simp [above]

/-- For any sources, evaluation context, grouping column, collation, names, threshold, rows,
result that the meaning of {name}`havingQuery` permits on the bag of the rows in the given context
({name}`Query.meaningOn`), and list {lit}`L` that the result permits
({name}`Bags.Ranked.arrange`), {lit}`L` is {name}`KeptCounts` of the column's cell. Proof sketch:
{name}`groupedLists_of_meaning` and {name}`keptLists_of_meaning`, with the partition of the groups
({name}`keyPartition_groups`). -/
theorem keptCounts_of_meaning :
    KeptCounts (·.getD index .null) collation threshold rows L :=
  ⟨_, keyPartition_groups (context := context) (.column index) collation rows,
    keptLists_of_meaning source index collation names threshold permitted arranged⟩

end Belay.Sqlite
