import Belay.Sqlite.Queries.Evaluation.GroupedCounts

set_option doc.verso true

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
