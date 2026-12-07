import Belay.Sqlite.Model.Schema.Dispatch.ExpressionAgreement

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- A query with an empty subquery list and no inherited aggregate slots keeps its block
evaluator. Its readiness check accounts for all choices of that block. -/
@[simp] theorem Query.nestedAnswer_nil (q : Query) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (ran : Option (SourceRows × QueryRun))
    (fresh : ctx.aggregates = []) : q.nestedAnswer [] ctx db initial ran = none := by
  simp [nestedAnswer, readerRoot?, fresh, structuralAnswer, usesBlock, guard, failure, bind,
    Option.bind]

/-- The statement context starts with empty aggregate slots. At depth zero the plain
context supplies them. A positive depth constructs a new context with the same default. -/
@[simp] theorem statementContext_aggregates (clock : Int) (counts : Counters)
    (ps : List Value) (db : Database) (subs : List Query) (initial : Option Database) :
    (statementContext clock counts ps db subs initial).aggregates = [] := by
  unfold statementContext
  generalize subs.length = depth
  cases depth <;> rfl

variable {a b : Database} {x y : Option Database}

/-- The extra dispatch answer agrees when every source of the query and its subqueries
agrees and the present runs are equal. Source agreement preserves the sample, readiness,
admission and listing at each linked occurrence. -/
theorem Query.structuralAnswer_agrees (q : Query) (subs : List Query) (ctx : EvalContext)
    (own : Query.Agrees a b x y q) (nested : ∀ t ∈ subs, Query.Agrees a b x y t)
    (ran : Option (SourceRows × QueryRun)) :
    q.structuralAnswer subs ctx a x ran = q.structuralAnswer subs ctx b y ran := by
  unfold structuralAnswer
  apply Option.bind_congr
  intro _ _
  apply Option.bind_congr
  intro root link
  have same : root.subs = subs := by
    unfold Query.link? at link
    split at link <;> try contradiction
    split at link <;> cases link
    rfl
  have trees := root.all _ own (same ▸ nested)
  have children := trees.2.1
  have readiness : root.readiness ctx a x = root.readiness ctx b y := by
    simp only [LinkedRoot.readiness, LinkedRoot.run, Occurrences.run_agrees _ ctx trees,
      Occurrences.run_agrees _ ctx children, Occurrences.endings_agrees _ ctx trees,
      Occurrences.endings_agrees _ ctx children]
  rw [readiness]; apply Option.bind_congr
  intro ending _
  simp only [LinkedRoot.run, LinkedRoot.onlyRanking, Occurrences.run_agrees _ ctx trees,
    Occurrences.admits_agrees _ ctx trees, Occurrences.onlyRankings_agrees _ ctx trees]

/-- A successful expression link carries the body list that the caller supplied.
Each successful branch constructs its certificate with that list. -/
theorem Query.subs_of_linkReaders {q : Query} {subs : List Query} {p : ExpressionRoot q}
    (linked : q.linkReaders? subs = some p) : p.subs = subs := by
  unfold linkReaders? at linked
  split at linked <;> try contradiction
  split at linked <;> cases linked
  rfl

/-- A selected expression root uses the supplied body list and has a nonempty reader
or aggregate scope. The two guards and the link give these properties. -/
theorem Query.readerRoot?_some {q : Query} {subs : List Query} {p : ExpressionRoot q}
    {ctx : EvalContext} (selected : q.readerRoot? subs ctx = some p) :
    p.subs = subs ∧ (p.expansion.bodies.isEmpty && ctx.aggregates.isEmpty) = false := by
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨_, linked, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, ok, eq⟩ := Option.bind_eq_some_iff.mp step
  cases eq
  refine ⟨q.subs_of_linkReaders linked, ?_⟩
  cases h : p.expansion.bodies.isEmpty && ctx.aggregates.isEmpty <;> simp_all [guard, failure]

/-- A fresh block that uses only plain scans uses its raw evaluator. Its scalar flags
already test which first cells are possible. Uncut membership and existence do not read
row order. An absent link also uses block dispatch. -/
theorem Query.nestedAnswer_of_plainScans {q : Query} {subs : List Query} (ctx : EvalContext)
    (db : Database) (initial : Option Database) (ran : Option (SourceRows × QueryRun))
    (fresh : ctx.aggregates = []) (plain : q.plainScans subs = true)
    (block : q.usesBlock subs = true) : q.nestedAnswer subs ctx db initial ran = none := by
  unfold nestedAnswer
  split
  · rename_i p h
    simp [ExpressionRoot.answer, (q.readerRoot?_some h).1, plain, fresh]
  · simp [structuralAnswer, block, guard, failure, bind, Option.bind]

/-- Dispatch agrees on databases with equal source observations in the root and every body.
For a root with readers, the sample, admission and ending depend only on these observations.
A root without readers uses structural agreement. -/
theorem Query.nestedAnswer_agrees (q : Query) (subs : List Query) (ctx : EvalContext)
    (own : Query.Agrees a b x y q) (nested : ∀ t ∈ subs, Query.Agrees a b x y t)
    (ran : Option (SourceRows × QueryRun)) :
    q.nestedAnswer subs ctx a x ran = q.nestedAnswer subs ctx b y ran := by
  unfold nestedAnswer
  cases link : q.readerRoot? subs ctx with
  | none => exact q.structuralAnswer_agrees subs ctx own nested ran
  | some p =>
      obtain ⟨same, reader⟩ := q.readerRoot?_some link
      have agree : ∀ t ∈ p.subs, Query.Agrees a b x y t := same ▸ nested
      simp only [ExpressionRoot.answer, ExpressionRoot.withTable, p.sampleLevels_agree ctx agree,
        Query.source_agrees ctx _ _ _ _ q own, p.checkBodies_agree _ agree,
          p.tree.checkReads_agrees (p.all _ own agree),
        p.totalReads_agrees ctx agree, p.readerReadiness_agrees ctx own agree reader,
        p.tree.onlyRankings_agrees _ (p.all _ own agree),
        p.tree.admits_agrees _ (p.all _ own agree),
          p.sampleRun_agrees ctx own agree] <;> repeat' congr 1

/-- The permitted query results agree under the same source contract. Proof sketch:
rewrite context and source rows, including the absent-source case. -/
theorem Query.possibleOn_agrees (query : Query) (clock : Int) (counters : Counters) (parameters :
    List Value)
    (first second : Database) (queries : List Query) (before after : Option Database)
    (own : Query.Agrees first second before after query)
    (nested : ∀ other ∈ queries, Query.Agrees first second before after other) :
    query.possibleOn clock counters parameters first queries before =
      query.possibleOn clock counters parameters second queries after := by
  unfold Query.possibleOn
  simp only [statementContext_agrees clock counters parameters first second queries before after
    nested,
    query.runOn_agrees clock counters parameters first second queries before after own nested,
    query.nestedAnswer_agrees queries _ own nested,
    Query.source_agrees _ first second before after query own]

end Belay.Sqlite.Model.Resolved
