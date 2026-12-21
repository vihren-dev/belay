module

public import Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
public import Belay.Sqlite.Model.Query.Calm.OperandReadiness
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.SourceOccurrenceAgreementLaws
import all Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedListingLaws
import all Belay.Sqlite.Model.Query.Steps.SourceOccurrenceAgreementLaws

public section

set_option doc.verso true

/-! Agreement of the listed rankings on equal input rows. -/

namespace Belay.Sqlite.Model.Resolved
variable {a b : Database} {x y : Option Database}

/-- Equal source observations give the same row and width bounds. The table observation
includes its shape and stored rows in its selected database. -/
theorem Query.scanSize_agrees (q : Query) (own : Query.Agrees a b x y q) :
    q.scanSize a x = q.scanSize b y := by
  unfold scanSize
  split <;> try rfl
  · rename_i i shape
    have same := own ⟨.inner,.table i,none⟩ (by simp [shape])
    change a.table i = b.table i at same
    rw [same]
  · rename_i i shape
    have same := own ⟨.inner,.initialTable i,none⟩ (by simp [shape])
    change x.bind (·.table i) = y.bind (·.table i) at same
    rw [same]

/-- When the root sources and all supplied body sources agree, every budget gives the same
list in the same order or declines on both databases. The root scan gives the same keys
and size. At each key the descriptor reads equal inputs on equal sample stacks. -/
theorem ExpressionRoot.listings_agree {q : Query} (p : ExpressionRoot q) (ctx : EvalContext)
    (root : Query.Agrees a b x y q) (subs : ∀ t ∈ p.subs, Query.Agrees a b x y t) (fuel : Nat) :
    p.listings ctx a x fuel = p.listings ctx b y fuel := by
  unfold listings
  apply congrArg (Option.filter _)
  congr 1
  · unfold concatListings
    split <;> try rfl
    rename_i body one
    have own := subs body.query (List.mem_of_getElem? (p.checked body (by simp [one])).1)
    simp only [subqueryContext, Query.concatInputs, body.query.scanSize_agrees own,
      fun context => body.query.joinOccurrences_agrees context body.query.sources own]

  · funext _
    unfold keyListings
    split <;> try rfl
    rename_i body one
    have all := p.body_all _ subs body (by simp [one])
    have sample := congrArg (fun ls : List EvalContext => (ls.headD ctx).subqueries)
      (p.sampleLevels_agree ctx subs (body.height + 1))
    change p.read [] a x _ = p.read [] b y _ at sample
    have inputs (key fuel) :
        body.inputArrangements (p.levels ctx a x [] body.height) a x key fuel =
          body.inputArrangements (p.levels ctx b y [] body.height) b y key fuel := by
      rw [p.sampleLevels_agree ctx subs]
      unfold ExpressionBody.inputArrangements ExpressionBody.fixedInputs ExpressionBody.cutInputs
      cases p.levels ctx b y [] body.height with
      | nil => rfl
      | cons c tail =>
        cases tail with
        | nil =>
          simp only [body.tree.onlyRankings_agrees c all _ (some []),
            body.query.joinOccurrences_agrees c body.query.sources all.1]
        | cons d ds =>
          simp only [body.tree.onlyRankings_agrees c all _ (some (d :: ds)),
            body.children.onlyRankings_agrees d all.2.1 _ (some ds),
            body.children.run_agrees d all.2.1 _ _ (some ds),
            body.query.joinOccurrences_agrees c body.query.sources all.1]
    simp only [p.totalReads_agrees ctx subs, q.scanSize_agrees root,
      q.joinOccurrences_agrees ctx q.sources root, inputs, sample]

/-! Agreement of nested query answers when the observed sources agree. -/

/-- A query with an empty subquery list and no inherited aggregate slots keeps its block
evaluator. Its readiness check accounts for all choices of that block. -/
@[simp] theorem Query.nestedAnswer_nil (q : Query) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (ran : Option (SourceRows × QueryRun))
    (fresh : ctx.aggregates = []) : q.nestedAnswer [] ctx db initial ran = none := by
  simp [nestedAnswer, readerRoot?, fresh, structuralAnswer, linkedAnswer, usesBlock, guard,
    failure, bind, Option.bind]

attribute [simp] statementContext_aggregates

/-- The answer of the structural link agrees when every source of the query and its
subqueries agrees and the present runs are equal. Source agreement preserves the sample,
readiness, admission and listing at each linked occurrence. -/
theorem Query.linkedAnswer_agrees (q : Query) (subs : List Query) (ctx : EvalContext)
    (own : Query.Agrees a b x y q) (nested : ∀ t ∈ subs, Query.Agrees a b x y t)
    (ran : Option (SourceRows × QueryRun)) :
    q.linkedAnswer subs ctx a x ran = q.linkedAnswer subs ctx b y ran := by
  unfold linkedAnswer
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
  have readiness : root.readiness ctx a x = root.readiness ctx b y := by
    simp only [LinkedRoot.readiness, LinkedRoot.run, Occurrences.run_agrees _ ctx trees,
      Occurrences.endings_agrees _ ctx trees]
  rw [readiness]; apply Option.bind_congr
  intro ending _
  simp only [LinkedRoot.run, LinkedRoot.onlyRanking, Occurrences.run_agrees _ ctx trees,
    Occurrences.admits_agrees _ ctx trees, Occurrences.onlyRankings_agrees _ ctx trees]

/-- For every query, list of subqueries, context and optional run, present or absent,
that the two calls share: if the query and each
subquery in the list agree on two pairs of a database and an optional initial database
({name}`Query.Agrees`), the structural answers on the two pairs are equal. Proof sketch:
{name}`Query.linkedAnswer_agrees` gives equal linked answers. The refusal of an absent
linked answer reads the query, its subqueries and the single ranking of the link, which
agreement preserves. -/
theorem Query.structuralAnswer_agrees (q : Query) (subs : List Query) (ctx : EvalContext)
    (own : Query.Agrees a b x y q) (nested : ∀ t ∈ subs, Query.Agrees a b x y t)
    (ran : Option (SourceRows × QueryRun)) :
    q.structuralAnswer subs ctx a x ran = q.structuralAnswer subs ctx b y ran := by
  have only : (q.link? subs).any (fun root => (root.onlyRanking ctx a x).isSome) =
      (q.link? subs).any (fun root => (root.onlyRanking ctx b y).isSome) := by
    cases link : q.link? subs with
    | none => simp only [Option.any_none]
    | some root =>
      have same : root.subs = subs := by
        unfold Query.link? at link
        split at link <;> try contradiction
        split at link <;> cases link
        rfl
      simp only [Option.any_some, LinkedRoot.onlyRanking,
        Occurrences.onlyRankings_agrees _ ctx (root.all _ own (same ▸ nested))]
  simp only [structuralAnswer, q.linkedAnswer_agrees subs ctx own nested ran, only]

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

/-- For every expression root and present run that passes {name}`Query.readyWith`,
{name}`ExpressionRoot.answer` keeps the block answer if all the following conditions hold.

* The root has a source and is listable on its rows in the context of the read table.
* It has no structural children or its occurrence tree has a unique ranking for each block.
* Each reached expression read passes the fixed-observation check.

Proof sketch: These conditions satisfy the fixed-result branch of {name}`ExpressionRoot.answer`. -/
theorem ExpressionRoot.answer_of_fixed {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (ran : SourceRows × QueryRun)
    (ready : q.readyWith p.subs base (some ran) = true) {src : SourceRows}
    (found : q.source base db initial = some src)
    (listed : q.listableOn (p.withTable base db initial [] p.subs.length) src.rows = true)
    (children : (p.expansion.children == .nil ||
      (p.tree.onlyRankings (p.withTable base db initial [] p.subs.length) db initial none).isSome)
        = true)
    (reads : p.tree.checkReads db initial (p.checkBodies base db initial false true p.subs.length)
      (p.withTable base db initial [] p.subs.length)
      (p.levels base db initial [] p.subs.length).tail none = true) :
    p.answer base db initial (some ran) = none := by
  simp [ExpressionRoot.answer, ready, found, listed, children, reads]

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
  · simp [structuralAnswer, linkedAnswer, block, guard, failure, bind, Option.bind]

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
        p.listings_agree ctx own agree, p.totalReads_agrees ctx agree,
        p.readerReadiness_agrees ctx own agree reader,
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
