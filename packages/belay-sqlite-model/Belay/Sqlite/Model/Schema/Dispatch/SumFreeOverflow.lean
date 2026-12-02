import Belay.Sqlite.Model.Schema.Dispatch.QueryReadinessLaws

set_option doc.verso true

/-! A syntactic condition under which no arrangement of an aggregate query overflows: the query
calls no {lit}`SUM` ({lit}`Query.sumFree`). Each other aggregate call never overflows
({name}`Belay.Sqlite.Model.Resolved.Aggregate.overflowExit`), so the overflow of the query
({lit}`Query.overflowOutcome`) is {lean}`some false` on all rows. -/

namespace Belay.Sqlite.Model.Resolved

/-- Whether an aggregate call is a {lit}`SUM` call. For example,
{lean}`(Aggregate.sum (.column 0)).isSum` is true and {lean}`Aggregate.countRows.isSum` is false. -/
def Aggregate.isSum : Aggregate → Bool
  | .sum _ => true
  | .countRows | .count _ | .min .. | .max .. | .avg _ | .jsonGroupArray .. | .jsonGroupObject ..
  | .groupConcat .. | .total _ => false

/-- Whether no call that {name}`Query.overflowExits` reads is a {lit}`SUM` call: no call of
{name}`Query.aggregates` and no aggregate result column is a {lit}`SUM` call
({name}`Aggregate.isSum`). A query that is not an aggregate query can still have such a call in its
fields; the test reads the fields only. -/
def Query.sumFree (query : Query) : Bool :=
  query.aggregates.all (!·.isSum) &&
    query.columns.all fun
      | .aggregate call => !call.isSum
      | .scalar _ => true

/-- For each context, group and aggregate call that is not a {lit}`SUM` call: the overflow case
of the call over the group ({name}`Aggregate.overflowExit`) is {lean}`some RangeExit.never`.
Proof sketch: a case split on the call; the hypothesis excludes {lit}`SUM`, and every other call
has the overflow case {lean}`some RangeExit.never` by definition. -/
theorem Aggregate.overflowExit_of_not_sum (context : EvalContext) (group : List (List Value))
    {call : Aggregate} (notSum : call.isSum = false) :
    call.overflowExit context group = some .never := by
  cases call <;> simp_all [Aggregate.isSum, Aggregate.overflowExit]

/-- For each context, query that calls no {lit}`SUM` ({name}`Query.sumFree`) and group: each
overflow case that {name}`Query.overflowExits` gives is {lean}`some RangeExit.never`. Proof
sketch: each case comes from an aggregate call of the query ({name}`Query.aggregates`) or from
an aggregate result column; {name}`Query.sumFree` says that neither is a {lit}`SUM` call, so
{name}`Aggregate.overflowExit_of_not_sum` applies. -/
theorem Query.overflowExits_of_sumFree (context : EvalContext) {query : Query}
    (free : query.sumFree = true) (group : List (List Value)) :
    ∀ exit ∈ query.overflowExits context group, exit = some .never := by
  intro exit member
  simp only [Query.sumFree, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at free
  simp only [Query.overflowExits, List.mem_append, List.mem_map, List.mem_filterMap] at member
  rcases member with ⟨call, inside, rfl⟩ | ⟨column, inside, found⟩
  · exact Aggregate.overflowExit_of_not_sum _ _ (free.1 call inside)
  · cases column with
    | aggregate call =>
      cases found
      exact Aggregate.overflowExit_of_not_sum _ _ (by simpa using free.2 _ inside)
    | scalar _ => cases found

/-- For each context, query that calls no {lit}`SUM` ({name}`Query.sumFree`) and source rows:
the overflow of the query in each arrangement ({name}`Query.overflowOutcome`) is
{lean}`some false`. Proof sketch: every overflow case of every group is
{lean}`some RangeExit.never` ({name}`Query.overflowExits_of_sumFree`), so no case is
{lean}`some RangeExit.always` and all cases are {lean}`some RangeExit.never`. -/
theorem Query.overflowOutcome_of_sumFree {context : EvalContext} {query : Query}
    (free : query.sumFree = true) (rows : List (List Value)) :
    query.overflowOutcome context rows = some false := by
  unfold Query.overflowOutcome
  split
  · generalize queryGroups context query (filtered context query rows) = groups
    have never : ∀ exit ∈ groups.flatMap (query.overflowExits context), exit = some .never := by
      intro exit member
      obtain ⟨group, -, inside⟩ := List.mem_flatMap.mp member
      exact Query.overflowExits_of_sumFree context free group exit inside
    have notAlways : (groups.flatMap (query.overflowExits context)).contains
        (some RangeExit.always) = false := by
      rw [Bool.eq_false_iff]
      intro contained
      have := never _ (List.contains_iff_mem.mp contained)
      cases this
    have allNever : (groups.flatMap (query.overflowExits context)).all
        (· == some RangeExit.never) = true :=
      List.all_eq_true.mpr fun exit member => by simp [never exit member]
    simp only [notAlways, Bool.false_eq_true, ↓reduceIte, allNever]
  · rfl

end Belay.Sqlite.Model.Resolved
