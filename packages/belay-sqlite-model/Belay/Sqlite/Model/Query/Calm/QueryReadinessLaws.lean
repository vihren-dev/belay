module

public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
public import Belay.Sqlite.Model.Query.Eval.RunningSumLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.RunningSumLaws
import all Belay.Sqlite.Model.Query.Eval.SumOrderLaws
import all Belay.Sqlite.Model.Query.Steps.AggregateChoiceLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.GroupLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! Readiness proofs use these laws to rule out failure cases. A single query block
without aggregation cannot have aggregate overflow. When the readiness check does
not refuse, the source is faultless and the run cannot have a possible fault
({lit}`Fault.may`). These facts let callers reason about the remaining outcomes
without repeating the window and fault checks. -/

namespace Belay.Sqlite.Model.Resolved

/-- For each context, query that is not compound and not an aggregate query, and source rows: the
overflow of the query ({name}`Query.overflowOn`) is {lean}`some false`. Proof sketch: the bound
query keeps the aggregate flag ({name}`Query.bindWindow_some`). -/
theorem Query.overflowOn_of_not_aggregate {context : EvalContext} {query : Query}
    (single : query.compound = none) (aggregate : query.aggregate = false)
    (rows : List (List Value)) : query.overflowOn context rows = some false := by
  unfold Query.overflowOn
  rw [single]
  cases window : query.bindWindow context.parameters with
  | none => rfl
  | some bound =>
    obtain ⟨_, _, shape⟩ := Query.bindWindow_some context.parameters query bound window
    subst shape
    simp [Query.overflowOutcome, aggregate]

/-- For each context, query, source rows and run on which the readiness check
({name}`Query.readinessWith`) does not refuse: the source rows have the fault
{lean}`Fault.none`, and the fault of the run is not {lean}`Fault.may`. Proof sketch: the first
branch of {name}`Query.readinessWith` refuses when the source has a fault or the run has the fault
{lean}`Fault.may`; an answer that is not {lit}`refused` rules out that branch, which gives both
facts. -/
theorem Query.readinessWith_ne_refused {context : EvalContext} {query : Query}
    {source : SourceRows} {run : QueryRun} (ready : query.readinessWith context source run ≠
      .refused) :
    source.fault = .none ∧ run.fault ≠ .may := by
  unfold Query.readinessWith at ready
  by_cases refused : (source.fault != .none || run.fault == .may) = true
  · simp only [refused, ↓reduceIte, ne_eq, not_true_eq_false] at ready
  · simpa using refused

/-- A mismatch takes priority over overflow and a required function fault.
Proof sketch: expand the ordered tests in the error selector. -/
theorem QueryRun.error_eq (run : QueryRun) :
    run.error = (if run.mismatch then some .datatypeMismatch
      else if run.overflow then some .integerOverflow
      else if run.fault == .must then some .functionError else none) := by rfl

/-- A successful lookup reduces readiness to the check on the source rows.
Proof sketch: substitute the lookup result in the readiness test. -/
theorem Query.readiness_of_source {context : EvalContext} {query : Query} {database : Database}
    {initial : Option Database} {source : SourceRows}
    (found : query.source context database initial = some source) :
    query.readiness context database initial = query.readinessOn context source := by
  simp [Query.readiness, found]

/-- A clean single query with a bound window and no overflow has no failing run.
Proof sketch: reduce the source check and use the bound query's overflow result. -/
theorem Query.readiness_clean {context : EvalContext} {query bound : Query} {database : Database}
    {source : SourceRows} (found : query.source context database = some source)
    (single : query.compound = none) (window : query.bindWindow context.parameters = some bound)
    (safe : bound.overflowOutcome context source.rows = some false) (plain : source.fault = .none)
    (noMismatch : (query.run context source.rows).mismatch = false)
    (clean : (query.run context source.rows).fault = .none) :
    query.readiness context database = .noneFails := by
  rw [Query.readiness_of_source found]
  simp [Query.readinessOn, Query.readinessWith, plain, noMismatch, clean,
    Query.overflowOn, single, window, safe]

/-- A definite failing run requires a query without sources.
Proof sketch: read the first conjunct of the failure check. -/
theorem Query.sources_nil_of_mustFail {ctx : EvalContext} {q : Query} {rows : List (List Value)}
    (fails : q.mustFail ctx rows = true) : q.sources = [] := by
  simp only [Query.mustFail, Bool.and_eq_true, List.isEmpty_iff] at fails
  exact fails.1.1

/-- An ordinary SELECT checks overflow on the block with its bound window.
Proof sketch: select the noncompound arm and substitute the successful window binding. -/
theorem Query.overflowOn_of_bound {ctx : EvalContext} {q bound : Query} (rows : List (List Value))
    (single : q.compound = none) (window : q.bindWindow ctx.parameters = some bound) :
    q.overflowOn ctx rows = bound.overflowOutcome ctx rows := by
  simp [Query.overflowOn, single, window]

/-- Source faults, mismatch, overflow and function faults determine readiness in priority order.
Proof sketch: unfold the check on a completed run. -/
theorem Query.readinessWith_eq (context : EvalContext) (query : Query) (source : SourceRows) (run : QueryRun) :
    query.readinessWith context source run =
      if source.fault != .none || run.fault == .may then .refused
      else if run.mismatch then .fails .datatypeMismatch
      else match query.overflowOn context source.rows with
        | some true => .fails .integerOverflow
        | some false => if run.fault == .must then .fails .functionError else .noneFails
        | none => .refused := by rfl

/-- Nonaggregate queries skip the group overflow check. Proof sketch: the guard is false. -/
theorem Query.overflowOutcome_nonaggregate {q : Query} (simple : q.aggregate = false)
    (context : EvalContext) (rows : List (List Value)) : q.overflowOutcome context rows = some false := by
  simp [Query.overflowOutcome, simple]

/-- A faultless source and a certain compound that ends normally give a ready query.
Proof sketch: normal termination clears the compound fault and overflow flags. -/
theorem Query.readinessOn_compound {q : Query} {compound : Compound} {context : EvalContext}
    {source : SourceRows} (shape : q.compound = some compound) (clean : source.fault = .none)
    (ended : compound.ending context q (source.rows.headD []) = .done)
    (certain : (compound.combined context (source.rows.headD [])).2 = true) :
    q.readinessOn context source = .noneFails := by
  simp only [List.headD_eq_head?_getD] at ended certain
  simp [Query.readinessOn, Query.readinessWith, Query.overflowOn, shape, clean, Query.run,
    Query.compoundRun, ended, certain]

/-- The block coverage check excludes subqueries and compounds.
Proof sketch: compute the three conjuncts. -/
theorem Query.coveredWith_eq (query : Query) (subqueries : List Query) :
    query.coveredWith subqueries =
      (subqueries.isEmpty && query.compound.isNone && query.sources.all (!·.source.isSubquery)) := by rfl

/-- A table is never a nested query. Proof sketch: inspect the source constructor. -/
theorem Source.table_isSubquery (position : Nat) :
    (Source.table position).isSubquery = false := by rfl

/-! The overflow of an aggregate query over each valid certificate (ADR 0035, D6): the exact test
of each {lit}`SUM` call over each group ({lit}`Aggregate.overflowExit`) gives the answer of
{lit}`Query.overflowOutcome`. The answer {lean}`some true` shows that the overflow test of the
query ({lit}`Query.fails`) is true for each certificate whose arrangements are permutations of
their groups, and {lean}`some false` that it is false for each such certificate. The run of the
query reads this test only when its window binds. The answer {lean}`(none : Option Bool)` gives no
conclusion: the overflow depends on the certificate, or the test does not decide it, for example
for a {lit}`SUM` input whose integer weight is out of range. -/

/-- Whether each arrangement of the calls of a certificate is a permutation of its group: for
each group and each call or result column position, the arrangement of the choice
({name}`CallChoice.arrange`) is a permutation of the group. -/
def BlockCertificate.ArrangesGroups (certificate : BlockCertificate) : Prop :=
  ∀ group : List (List Value),
    (∀ call, (((certificate.group group).call call).arrange group).Perm group) ∧
      ∀ index, (((certificate.group group).columnCall index).arrange group).Perm group

/-- For each context, query, source rows and certificate that is valid for them
({name}`BlockCertificate.Valid`): each arrangement of the calls of the certificate is a
permutation of its group ({name}`BlockCertificate.ArrangesGroups`).
Proof sketch: a group without an entry and a call without an entry take the default choice, which
keeps the group; an entry of a valid certificate is valid, so its arrangement is a permutation. -/
theorem BlockCertificate.arrangesGroups_of_valid {context : EvalContext} {query : Query}
    {rows : List (List Value)} {certificate : BlockCertificate}
    (valid : certificate.Valid context query rows) : certificate.ArrangesGroups := by
  intro group
  unfold BlockCertificate.group
  cases found : certificate.groups.lookup group with
  | none => exact ⟨fun _ => List.Perm.refl _, fun _ => List.Perm.refl _⟩
  | some choice =>
    have entry := (valid.1 _ (mem_of_lookup_eq_some found)).2.2.2
    refine ⟨fun call => ?_, fun index => ?_⟩
    · show ((choice.calls.lookup call).getD {} |>.arrange group).Perm group
      cases e : choice.calls.lookup call with
      | none => exact List.Perm.refl _
      | some callChoice =>
        exact CallChoice.arrange_perm ((CallChoice.valid_iff _ _ _ _).mpr
          (entry.1 _ (mem_of_lookup_eq_some e)).2)
    · show ((choice.columns.lookup index).getD {} |>.arrange group).Perm group
      cases e : choice.columns.lookup index with
      | none => exact List.Perm.refl _
      | some callChoice =>
        obtain ⟨_, _, callValid⟩ := entry.2.1 _ (mem_of_lookup_eq_some e)
        exact CallChoice.arrange_perm ((CallChoice.valid_iff _ _ _ _).mpr callValid)

/-- For each context, group, choice and call: the call fails over the group with the choice
exactly when it fails over the arrangement of the choice with the default choice. Proof sketch:
for each constructor of {name}`Aggregate`, {name}`Aggregate.fails` reads the group only through
the arrangement of the choice, so both sides reduce to the same term. -/
theorem Aggregate.fails_arrange (context : EvalContext) (group : List (List Value))
    (choice : CallChoice) (call : Aggregate) :
    call.fails context group choice = call.fails context (choice.arrange group) := by
  cases call <;> rfl

/-- For each context, group, call and case {lit}`outcome`: if {name}`Aggregate.overflowExit`
gives {lit}`outcome`, then {lit}`outcome` describes the arrangements of the group for the
property "the call fails over this arrangement" ({name}`Aggregate.fails`). Proof sketch: for
{lit}`SUM`, {name}`Aggregate.sum_fails_describes`; each other call never fails. -/
theorem Aggregate.overflowExit_describes (context : EvalContext) (group : List (List Value))
    (call : Aggregate) (outcome : RangeExit)
    (test : call.overflowExit context group = some outcome) :
    outcome.Describes (fun arranged => call.fails context arranged = true) group := by
  cases call
  case sum operand => exact Aggregate.sum_fails_describes context operand group outcome test
  all_goals
    simp only [Aggregate.overflowExit, Option.some.injEq] at test
    subst test
    intro _ _ fails
    simp [Aggregate.fails] at fails

/-- For each context, group, call, choice whose arrangement is a permutation of the group, and case
{lit}`outcome` of {name}`Aggregate.overflowExit`: the call fails over the group with the choice
when the case is {name}`RangeExit.always`, and does not fail when it is {name}`RangeExit.never`.
When the case is {name}`RangeExit.sometimes` or the test gives no case, the theorem says nothing
about the call with the choice.
Proof sketch: by {name}`Aggregate.fails_arrange`, the call with the choice fails exactly when the
call with the default choice fails over the arrangement. The arrangement is a permutation of the
group, so {name}`Aggregate.overflowExit_describes` applies to it: the case {lit}`always` says that
the call fails over each permutation, and the case {lit}`never` that it fails over none. -/
theorem Aggregate.fails_of_exit {context : EvalContext} {group : List (List Value)}
    {call : Aggregate} {choice : CallChoice} (perm : (choice.arrange group).Perm group) :
    (call.overflowExit context group = some .always → call.fails context group choice = true) ∧
      (call.overflowExit context group = some .never → call.fails context group choice = false) :=
  ⟨fun test => (Aggregate.fails_arrange context group choice call).trans
      (Aggregate.overflowExit_describes context group call .always test _ perm),
    fun test => by
      rw [Aggregate.fails_arrange, Bool.eq_false_iff]
      exact Aggregate.overflowExit_describes context group call .never test _ perm⟩

/-- For each context, query, source rows and value {lit}`b`, if {name}`Query.overflowOutcome`
gives {lit}`b`: for each certificate whose arrangements are permutations of their groups
({name}`BlockCertificate.ArrangesGroups`), the query fails ({name}`Query.fails`) exactly when
{lit}`b` is true.
Proof sketch: an exit {name}`RangeExit.always` of a call over a group makes the arrangement of
the certificate fail; when each exit is {name}`RangeExit.never`, no arrangement fails. -/
theorem Query.fails_of_overflowOutcome {context : EvalContext} {query : Query}
    {rows : List (List Value)} {b : Bool} (outcome : query.overflowOutcome context rows = some b)
    {certificate : BlockCertificate} (arranges : certificate.ArrangesGroups) :
    query.fails context rows certificate = b := by
  unfold Query.overflowOutcome at outcome
  unfold Query.fails
  split at outcome
  · rename_i gate
    rw [gate, Bool.true_and]
    simp only at outcome
    split at outcome
    · rename_i always
      cases outcome
      obtain ⟨group, member, exit⟩ := List.mem_flatMap.mp (List.mem_of_elem_eq_true always)
      refine List.any_eq_true.mpr ⟨group, member, ?_⟩
      rw [Bool.or_eq_true]
      rcases List.mem_append.mp exit with exit | exit
      · obtain ⟨call, called, test⟩ := List.mem_map.mp exit
        exact Or.inl (List.any_eq_true.mpr
          ⟨call, called, (Aggregate.fails_of_exit ((arranges group).1 call)).1 test⟩)
      · obtain ⟨column, inColumns, test⟩ := List.mem_filterMap.mp exit
        cases column with
        | scalar _ => cases test
        | aggregate call =>
          simp only [Option.some.injEq] at test
          obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp inColumns
          exact Or.inr (List.any_eq_true.mpr ⟨(.aggregate call, index),
            List.mem_zipIdx_iff_getElem?.mpr found,
            (Aggregate.fails_of_exit ((arranges group).2 index)).1 test⟩)
    · split at outcome
      · rename_i never
        cases outcome
        rw [Bool.eq_false_iff]
        intro fails
        obtain ⟨group, member, fails⟩ := List.any_eq_true.mp fails
        have never : ∀ exit ∈ query.overflowExits context group, exit = some .never :=
          fun exit e => beq_iff_eq.mp
            (List.all_eq_true.mp never exit (List.mem_flatMap.mpr ⟨group, member, e⟩))
        simp only [Bool.or_eq_true, List.any_eq_true] at fails
        rcases fails with ⟨call, called, fails⟩ | ⟨⟨column, index⟩, inZip, fails⟩
        · rw [(Aggregate.fails_of_exit ((arranges group).1 call)).2
            (never _ (List.mem_append_left _ (List.mem_map_of_mem called)))] at fails
          cases fails
        · cases column with
          | scalar _ => cases fails
          | aggregate call =>
            change Aggregate.fails context group _ call = true at fails
            rw [(Aggregate.fails_of_exit ((arranges group).2 index)).2
              (never _ (List.mem_append_right _ (List.mem_filterMap.mpr
                ⟨.aggregate call, List.fst_mem_of_mem_zipIdx inZip, rfl⟩)))] at fails
            cases fails
      · cases outcome
  · rename_i gate
    cases outcome
    simp [Bool.not_eq_true] at gate ⊢
    exact fun aggregate limited => absurd (gate aggregate) limited

/-! A syntactic condition under which no arrangement of an aggregate query overflows: the query
calls no {lit}`SUM` ({lit}`Query.sumFree`). Each other aggregate call never overflows
({name}`Belay.Sqlite.Model.Resolved.Aggregate.overflowExit`), so the overflow of the query
({lit}`Query.overflowOutcome`) is {lean}`some false` on all rows. -/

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
