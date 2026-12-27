module

public import Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Calm.OperandReadiness
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
import Belay.Sqlite.Model.Forms.FormLaws
import all Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.FixedOperands
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedListingLaws
import all Belay.Sqlite.Model.Query.Steps.NestedReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.PairEndingLaws

public section

set_option doc.verso true

/-! Agreement on query-source observations from the current and initial databases.
One join, source-fold and nesting argument preserves complete query observations. -/

namespace Belay.Sqlite.Model.Resolved

/-- For the given current databases, optional initial databases and source:
* Both {name}`Source.table` and {name}`Source.rowidTable` require equal optional
  {name}`Database.table` lookups at the source position, including shape, rows and rowids.
* An initial table has equal optional lookups through the initial databases.
* A pragma has equal optional {name}`PragmaRows.rowsOn` results, including unsupported results.
* JSON and derived sources impose no database condition; they use the common evaluation
  context and intermediate rows. For example, two absent table lookups agree. -/
def Source.Agrees (first second : Database) (before after : Option Database) : Source → Prop
  | .table position | .rowidTable position => first.table position = second.table position
  | .initialTable position => before.bind (·.table position) = after.bind (·.table position)
  | .pragma rows => PragmaRows.rowsOn first rows = PragmaRows.rowsOn second rows
  | .each .. | .subquery .. => True

/-- For the given database pairs and query, every source satisfies {name}`Source.Agrees`.
A query without sources imposes no condition. -/
def Query.Agrees (first second : Database) (before after : Option Database) (query : Query) : Prop :=
  ∀ join ∈ query.sources, Source.Agrees first second before after join.source

/-- For any query, swapping both the current and initial databases
preserves {name}`Query.Agrees`. No source imposes an asymmetric condition.
Proof sketch: reverse the equality for each table or pragma. The
remaining source kinds require no database agreement. -/
theorem Query.Agrees.symm {first second : Database} {before after : Option Database}
    {q : Query} (h : q.Agrees first second before after) :
    q.Agrees second first after before := by
  intro join member
  have eq := h join member
  generalize join.source = src at eq ⊢
  cases src <;> simp only [Source.Agrees] at eq ⊢ <;> exact eq.symm

/-- Equal source observations give identical join steps, including missing-source failure,
outer-join widths and faults. Proof sketch: inspect the source and rewrite its lookup. -/
theorem QuerySource.join_agrees (context : EvalContext) (first second : Database)
    (before after : Option Database) (state : SourceRows) (join : QuerySource)
    (agree : Source.Agrees first second before after join.source) :
    QuerySource.join context first before state join = QuerySource.join context second after state join := by
  obtain ⟨kind, source, condition⟩ := join
  cases source <;> simp only [Source.Agrees] at agree <;>
    simp only [QuerySource.join, agree]

/-- A single traversal lifts source agreement through the optional join fold. Proof sketch:
rewrite its head step and use the induction hypothesis on a successful intermediate state. -/
theorem foldlM_join_agrees (context : EvalContext) (first second : Database) (before after : Option Database) :
    ∀ (sources : List QuerySource) (state : SourceRows),
      (∀ join ∈ sources, Source.Agrees first second before after join.source) →
      sources.foldlM (QuerySource.join context first before) state =
        sources.foldlM (QuerySource.join context second after) state
  | [], _, _ => rfl
  | join :: rest, state, agree => by
    simp only [List.foldlM, QuerySource.join_agrees context first second before after state join
      (agree join (by simp))]
    cases QuerySource.join context second after state join with
    | none => rfl
    | some next =>
      exact foldlM_join_agrees context first second before after rest next
        (fun member found => agree member (by simp [found]))

/-- For every common context and query whose source observations agree, the optional
source rows are equal. Proof sketch: {name}`foldlM_join_agrees` at the empty-row seed. -/
theorem Query.source_agrees (context : EvalContext) (first second : Database)
    (before after : Option Database) (query : Query) (agree : Query.Agrees first second before after query) :
    query.source context first before = query.source context second after :=
  foldlM_join_agrees context first second before after query.sources _ agree

/-- For every common context, outer row and query whose source observations agree,
the optional correlated source rows are equal. Proof sketch: {name}`foldlM_join_agrees`
at the normalized outer-row seed. -/
theorem Query.sourceAfter_agrees (context : EvalContext) (first second : Database)
    (before after : Option Database) (outer : List Value) (query : Query)
    (agree : Query.Agrees first second before after query) :
    query.sourceAfter context outer first before = query.sourceAfter context outer second after :=
  foldlM_join_agrees context first second before after query.sources _ agree

/-- Equal sources give equal complete subquery runs: faults, ending and all certainty
fields are retained. Proof sketch: rewrite the only database-dependent input. -/
theorem Query.subqueryRun_agrees (context : EvalContext) (first second : Database)
    (before after : Option Database) (outer : List Value) (query : Query)
    (agree : Query.Agrees first second before after query) :
    query.subqueryRun context first outer before = query.subqueryRun context second outer after := by
  unfold Query.subqueryRun
  rw [Query.sourceAfter_agrees context first second before after outer query agree]

/-- Agreement for every nested query gives equal contexts at every depth. Proof sketch:
induct on the nesting budget, then apply subquery-run agreement at each queried index. -/
theorem subqueryContext_agrees (clock : Int) (counters : Counters) (parameters : List Value)
    (first second : Database) (queries : List Query) (before after : Option Database)
    (agree : ∀ query ∈ queries, Query.Agrees first second before after query) :
    ∀ depth : Nat,
      subqueryContext clock counters parameters first queries before depth =
        subqueryContext clock counters parameters second queries after depth
  | 0 => rfl
  | depth + 1 => by
    have below := subqueryContext_agrees clock counters parameters first second queries before after agree depth
    simp only [subqueryContext, below]
    congr 1
    funext index outer
    cases found : queries[index]? with
    | none => rfl
    | some query =>
      exact Query.subqueryRun_agrees _ first second before after outer query
        (agree query (List.mem_of_getElem? found))

/-- For every common clock, counters, parameters and query list whose source observations
agree, the statement contexts are equal. Proof sketch: {name}`subqueryContext_agrees`
at the query-list length. -/
theorem statementContext_agrees (clock : Int) (counters : Counters) (parameters : List Value)
    (first second : Database) (queries : List Query) (before after : Option Database)
    (agree : ∀ query ∈ queries, Query.Agrees first second before after query) :
    statementContext clock counters parameters first queries before =
      statementContext clock counters parameters second queries after :=
  subqueryContext_agrees clock counters parameters first second queries before after agree _

/-- The full resolved run agrees when its main and nested sources agree. Proof sketch:
rewrite the common statement context and source rows, leaving the same evaluator. -/
theorem Query.runOn_agrees (query : Query) (clock : Int) (counters : Counters) (parameters : List Value)
    (first second : Database) (queries : List Query) (before after : Option Database)
    (own : Query.Agrees first second before after query)
    (nested : ∀ other ∈ queries, Query.Agrees first second before after other) :
    query.runOn clock counters parameters first queries before =
      query.runOn clock counters parameters second queries after := by
  unfold Query.runOn
  simp only [statementContext_agrees clock counters parameters first second queries before after nested,
    Query.source_agrees _ first second before after query own]

/-- Unread initial sources give agreement for any two initial databases. Proof sketch:
every source has a false initial-origin test, so only the unchanged current lookups remain. -/
theorem Query.Agrees.of_noInitial (database : Database) (before after : Option Database) (query : Query)
    (plain : query.readsInitial = false) : Query.Agrees database database before after query := by
  intro join member
  have unread := Query.no_initial_source plain member
  obtain ⟨kind, source, condition⟩ := join
  cases source <;> simp_all [Source.Agrees]

/-- Unread current sources give agreement for any two current databases. Proof sketch:
the false test excludes both current tables and pragmas; other lookups are unchanged. -/
theorem Query.Agrees.of_noCurrent (first second : Database) (initial : Option Database) (query : Query)
    (plain : query.readsCurrent = false) : Query.Agrees first second initial initial query := by
  intro join member
  have unread := Query.no_current_source plain member
  obtain ⟨kind, source, condition⟩ := join
  cases source <;> simp_all [Source.Agrees]

/-! Preservation of linked query occurrences when the sources agree. -/

variable {a b : Database} {x y : Option Database}

/-- Each query in the forest satisfies the given condition. An empty forest imposes
no condition. -/
def Occurrences.All (P : Query → Prop) : Occurrences → Prop
  | .nil => True
  | .cons q cs ss => P q ∧ cs.All P ∧ ss.All P

/-- If every supplied query satisfies a condition, each occurrence below an expanded
query satisfies it. Induct on the expansion depth, then on the list of child indices. -/
theorem Occurrences.all_expand (P : Query → Prop) (subs : List Query) (hs : ∀ q ∈ subs, P q)
    (n : Nat) (q : Query) {cs : Occurrences} (h : Query.expandChildren subs n q = some cs) :
    cs.All P := by
  induction n generalizing q cs with
  | zero => simp only [Query.expandChildren] at h; split at h <;> cases h; trivial
  | succ n ih =>
    obtain ⟨ps, ok, last⟩ := Option.bind_eq_some_iff.mp h
    clear h
    cases last
    generalize q.childIndices = indices at ok
    induction indices generalizing ps with
    | nil => cases ok; trivial
    | cons i rest tail =>
      simp only [List.mapM_cons] at ok
      cases found : subs[i]? <;> simp [found] at ok
      rename_i child
      cases below : Query.expandChildren subs n child <;> simp [below] at ok
      obtain ⟨other, ho, last⟩ := Option.bind_eq_some_iff.mp ok
      rw [← Option.some.inj last]
      exact ⟨hs _ (List.mem_of_getElem? found), ih _ below, tail other ho⟩

/-- If the root and every supplied query satisfy a condition, all linked occurrences
satisfy it. The link certificate fixes the expansion. -/
theorem LinkedRoot.all {q : Query} (r : LinkedRoot q) (P : Query → Prop)
    (own : P q) (subs : ∀ t ∈ r.subs, P t) : r.tree.All P := by
  have h := r.linked
  unfold Query.expand? at h
  obtain ⟨cs, ok, last⟩ := Option.bind_eq_some_iff.mp h
  injection last with eq
  cases eq
  exact ⟨own, Occurrences.all_expand P _ subs _ _ ok, trivial⟩

/-- Agreement on every source preserves its occurrence join with the same child results.
Induct over the sources. A derived source takes its rows from the supplied child run. -/
theorem Query.joinOccurrences_agrees (q : Query) (ctx : EvalContext)
    (sources : List QuerySource) (h : ∀ s ∈ sources, Source.Agrees a b x y s.source)
    (uses : List (Query × Option NestedResult)) (seed : SourceRows) (check : Bool := false) :
    q.joinOccurrences ctx a x sources uses seed check = q.joinOccurrences ctx b y sources uses
      seed check := by
  induction sources generalizing uses seed with
  | nil => cases uses <;> rfl
  | cons s rest ih =>
    have tail := ih (fun t m => h t (List.mem_cons_of_mem _ m))
    have equal := QuerySource.join_agrees ctx a b x y seed s (h s (by simp))
    cases shape : s.source <;> simp only [Query.joinOccurrences, shape, equal, tail]

/-- Every certificate gives equal runs on databases that agree at each occurrence.
Induct into children and siblings, then rewrite the joined source of a block. -/
theorem Occurrences.run_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (c : t.Cert) (outer : Option (List Value)) (below :
      Option (List EvalContext) := none) :
    t.run ctx a x c outer below = t.run ctx b y c outer below := by
  induction t generalizing ctx outer below with
  | nil => rfl
  | cons q cs ss children siblings =>
    obtain ⟨own, hc, hs⟩ := h
    have joins := fun uses seed => q.joinOccurrences_agrees ctx q.sources own uses seed true
    cases below with
    | none => simp only [run, children _ hc, siblings _ hs, Query.runBlockOccurrences,
        q.joinOccurrences_agrees ctx q.sources own, joins]
    | some ls =>
      cases ls <;> simp only [run, children _ hc, siblings _ hs, Query.runBlockOccurrences,
        q.joinOccurrences_agrees ctx q.sources own, joins]

/-- The listing is the same when all sources agree. Induct over the forest, then use
the same joined inputs and the same listings for the children of each block. -/
theorem Occurrences.onlyRankings_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (outer : Option (List Value))
    (below : Option (List EvalContext) := none) :
    t.onlyRankings ctx a x outer below = t.onlyRankings ctx b y outer below := by
  induction t generalizing ctx below outer with
  | nil => rfl
  | cons q cs ss children siblings =>
    obtain ⟨own, hc, hs⟩ := h
    simp only [onlyRankings, fun ctx => children ctx hc, fun ctx => siblings ctx hs,
      fun ctx c cells ls => cs.run_agrees ctx hc c cells ls, Query.onlyBlockRanking,
      q.joinOccurrences_agrees ctx q.sources own]

/-- Fixed operand rows agree at each index. Induct down the siblings and use the same
listing for the first occurrence at the requested index. -/
private theorem Occurrences.rowsAt_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (outer : Option (List Value)) :
    t.rowsAt ctx a x outer = t.rowsAt ctx b y outer := by
  funext i
  induction t generalizing i with
  | nil => rfl
  | cons q cs ss _ siblings =>
    obtain ⟨own, hc, hs⟩ := h
    cases i with
    | zero =>
      have first : (cons q cs nil).All (Query.Agrees a b x y) := ⟨own, hc, trivial⟩
      simp only [rowsAt, firstRows, onlyRankings_agrees _ ctx first _ none]
    | succ i => exact siblings hs i

/-- The operand availability test agrees for each list of endings. Each flat operand
reads the same source join. Induct down the sibling list. -/
private theorem Occurrences.knownRanks_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (outer : Option (List Value)) (es : List (Option RunEnd)) :
    t.knownRanks ctx a x outer es = t.knownRanks ctx b y outer es := by
  induction t generalizing es with
  | nil => cases es <;> rfl
  | cons q cs ss _ siblings =>
    obtain ⟨own, hc, hs⟩ := h
    cases es <;> simp only [knownRanks, Query.flatInputs, siblings hs,
      q.joinOccurrences_agrees ctx q.sources own]

/-- Every occurrence has the same readiness summary under source agreement.
The tests of a block or compound read only joined rows, listings and child summaries.
Induct into both subtrees. -/
theorem Occurrences.endings_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (outer : Option (List Value)) :
    t.endings ctx a x outer = t.endings ctx b y outer := by
  induction t generalizing outer with
  | nil => rfl
  | cons q cs ss children siblings =>
    obtain ⟨own, hc, hs⟩ := h
    simp only [endings, children hc, siblings hs, cs.rowsAt_agrees ctx hc,
      cs.knownRanks_agrees ctx hc]
    cases q.compound with
    | some => rfl
    | none =>
      cases cs with
      | nil => simp only [Query.leafEnding, q.joinOccurrences_agrees ctx q.sources own]
      | cons child ds rest =>
        cases rest <;>
          simp only [Query.uncoveredJoin, Query.uncertainSource, firstRows,
            onlyRankings_agrees _ ctx hc _ none,
            run_agrees _ ctx hc, q.joinOccurrences_agrees ctx q.sources own] <;>
          repeat' first | rfl | split

/-- The admission tests agree on two databases whenever all sources agree.
Induct over occurrences and use join agreement at a DISTINCT block. -/
theorem Occurrences.admits_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (outer : Option (List Value)) (reads : Bool) :
    t.admits ctx a x outer reads = t.admits ctx b y outer reads := by
  induction t generalizing outer reads with
  | nil => rfl
  | cons q cs ss children siblings =>
    obtain ⟨own, hc, hs⟩ := h
    simp only [admits, run_agrees _ ctx hc, q.joinOccurrences_agrees ctx q.sources own,
      children hc, siblings hs]

/-! Properties inherited by every linked expression reader. -/

/-- Each pair whose query and children satisfy a property contributes only occurrences
with that property. Induct on the pairs in written order. -/
private theorem all_children (P : Query → Prop) (xs : List (Query × Occurrences))
    (ok : ∀ x ∈ xs, P x.1 ∧ x.2.All P) : (Occurrences.ofChildren xs).All P := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨(ok x (by simp)).1, (ok x (by simp)).2,
      ih fun y hy => ok y (by simp [hy])⟩

/-- Every structural child of a successful reader expansion comes from the supplied
query list. Induct on fuel and follow the two successful lookups for each child. -/
private theorem all_readers (P : Query → Prop) (subs : List Query) (hs : ∀ t ∈ subs, P t)
    (n : Nat) (q : Query) {e : ExpressionExpansion} (h : q.expandReaders? subs n = some e) :
    e.children.All P := by
  induction n generalizing q e with
  | zero | succ _ =>
    rw [Query.expandReaders?] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    obtain ⟨_, _, _, _, parts, hp, children, hc, _, _, _, _, _, _, _, _, eq⟩ := h
    cases eq
    apply all_children P children
    intro x hx
    obtain ⟨idx, _, got⟩ := mapM_option_mem _ _ _ hc x hx
    obtain ⟨item, found, result⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨part, hit, rfl⟩ := Option.map_eq_some_iff.mp found
    cases result
    obtain ⟨i, _, visit⟩ := mapM_option_mem _ _ _ hp _ (List.mem_of_find?_eq_some hit)
    obtain ⟨child, source, expanded⟩ := Option.bind_eq_some_iff.mp visit
    first
    | contradiction
    | obtain ⟨sub, below, eq⟩ := Option.bind_eq_some_iff.mp expanded
      cases eq
      exact ⟨hs _ (List.mem_of_getElem? source), by solve_by_elim⟩

/-- The root and each structural descendant satisfy any property of the root and all body
queries. Inspect the link and apply the corresponding expansion law. -/
theorem ExpressionRoot.all {q : Query} (p : ExpressionRoot q) (P : Query → Prop)
    (own : P q) (subs : ∀ t ∈ p.subs, P t) : p.tree.All P := by
  refine ⟨own, ?_, trivial⟩
  have h := p.linked
  unfold Query.expressionExpansion? at h
  split at h
  · rename_i r hr
    split at h
    · exact all_readers P _ subs _ _ h
    · rw [← Option.some.inj h]
      have same : r.subs = p.subs := by
        unfold Query.link? at hr
        split at hr <;> try contradiction
        split at hr <;> cases hr
        rfl
      exact (r.all P own (same ▸ subs)).2.1
  · exact all_readers P _ subs _ _ h

end Belay.Sqlite.Model.Resolved
