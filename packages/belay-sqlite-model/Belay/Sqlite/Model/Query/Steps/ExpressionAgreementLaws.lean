module

import all Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import all Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.SingleRanking
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.ExpressionBodySoundLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.OccurrenceAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.ReaderOccurrenceLaws
import all Belay.Sqlite.Model.Query.Steps.SourceAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
public import Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Calm.SingleRanking
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.OccurrenceAgreementLaws
public import Belay.Sqlite.Model.Query.Steps.SourceAgreementLaws

public section

set_option doc.verso true

/-! Agreement of expression readers over two databases. -/

namespace Belay.Sqlite.Model.Resolved
variable {a b : Database} {x y : Option Database}

/-- Each checked descriptor and its descendants satisfy a property of all supplied bodies.
The two checked lookups identify the query and its structural expansion. -/
theorem ExpressionRoot.body_all {q : Query} (p : ExpressionRoot q) (P : Query → Prop)
    (subs : ∀ t ∈ p.subs, P t) (body : ExpressionBody) (mem : body ∈ p.expansion.bodies) :
    body.tree.All P := by
  obtain ⟨index, shape, _⟩ := p.checked body mem
  unfold Query.expand? at shape
  obtain ⟨cs, tree, eq⟩ := Option.bind_eq_some_iff.mp shape
  have same := (Occurrences.cons.inj (Option.some.inj eq)).2.1
  exact ⟨subs _ (List.mem_of_getElem? index), same ▸ Occurrences.all_expand P _ subs _ _ tree,
    trivial⟩

/-- Each depth of the sample supplies the same contexts on agreeing databases.
The zero-depth context uses only statement bindings. At each successor, every descriptor
runs its structural sample on equal contexts and agreeing sources. -/
theorem ExpressionRoot.sampleLevels_agree {q : Query} (p : ExpressionRoot q) (ctx : EvalContext)
    (subs : ∀ t ∈ p.subs, Query.Agrees a b x y t) (n : Nat) :
    p.levels ctx a x [] n = p.levels ctx b y [] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [levels, ih]
    congr 2
    funext i row
    simp only [read, List.find?_nil, Id.run, pure, Pure.pure]
    split <;> try rfl
    rename_i body found
    have all := p.body_all _ subs body (List.mem_of_find?_eq_some found)
    simp only [ExpressionBody.run,
      fun ctx c cells ls => Occurrences.run_agrees _ ctx all c cells ls]

/-- Every sample has the same optional result under agreement of all query sources.
Rewrite the depth stack and the structural run in each branch. -/
theorem ExpressionRoot.sampleRun_agrees {q : Query} (p : ExpressionRoot q) (ctx : EvalContext)
    (own : Query.Agrees a b x y q) (subs : ∀ t ∈ p.subs, Query.Agrees a b x y t) :
    p.run ctx a x p.sample = p.run ctx b y p.sample := by
  simp only [run, sample, p.sampleLevels_agree ctx subs,
    fun ctx c row ls => Occurrences.run_agrees _ ctx (p.all _ own subs) c row ls]

/-- Present-table tests use only the table observation for the selected source. -/
private theorem present_agrees (j : QuerySource) (h : Source.Agrees a b x y j.source) :
    j.presentTable a x = j.presentTable b y := by
  cases j with
  | mk k s cond => cases s <;> simp_all [Source.Agrees, QuerySource.presentTable]

/-- Equal tests on every member of a list give equal universal checks.
Convert both Boolean tests to quantification over list members. -/
private theorem all_congr_mem {α} (xs : List α) {f g : α → Bool}
    (h : ∀ a ∈ xs, f a = g a) : xs.all f = xs.all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun ok a ha => (h a ha) ▸ ok a ha, fun ok a ha => (h a ha).symm ▸ ok a ha⟩

/-- Totality of a leaf is equal on agreeing databases. Only the table checks read
the databases. All bindings and allowed read indices are the same. -/
private theorem totalLeaf_agrees (q : Query) (own : Query.Agrees a b x y q) (ps : List Value)
    (allowed : Nat → Bool) : q.totalLeaf a x ps allowed = q.totalLeaf b y ps allowed := by
  have tables : q.sources.all (QuerySource.presentTable a x) =
      q.sources.all (QuerySource.presentTable b y) := by
    apply all_congr_mem
    exact fun j mem => present_agrees j (own j mem)
  simp only [Query.totalLeaf, tables]

/-- The total-read test agrees on all descriptors. A fixed leaf uses structural endings.
Every other leaf uses the table-existence test on its own sources. -/
theorem ExpressionRoot.totalReads_agrees {q : Query} (p : ExpressionRoot q) (ctx : EvalContext)
    (subs : ∀ t ∈ p.subs, Query.Agrees a b x y t) :
    p.totalReads ctx a x = p.totalReads ctx b y := by
  apply all_congr_mem
  intro body mem
  have all := p.body_all _ subs body mem
  simp only [ExpressionBody.fixedLeaf, subqueryContext, Occurrences.endings_agrees _ _ all,
    totalLeaf_agrees _ all.1]

/-- For a root with readers or inherited aggregate values, its readiness test has the same
ending under source agreement. The tests use totality and the sample run. -/
theorem ExpressionRoot.readerReadiness_agrees {q : Query} (p : ExpressionRoot q)
    (ctx : EvalContext) (own : Query.Agrees a b x y q)
    (subs : ∀ t ∈ p.subs, Query.Agrees a b x y t)
    (reader : (p.expansion.bodies.isEmpty && ctx.aggregates.isEmpty) = false) :
    p.readiness ctx a x = p.readiness ctx b y := by
  simp only [readiness, reader, Bool.false_eq_true, ↓reduceIte, p.totalReads_agrees ctx subs,
    totalLeaf_agrees _ own, p.sampleRun_agrees ctx own subs]

/-- The fixed-observation test reads equal structural rankings whenever all sources agree.
An existence test that depends only on emptiness also has the same answer. -/
private theorem fixed_agrees (body : ExpressionBody) (ctx : EvalContext)
    (all : body.tree.All (Query.Agrees a b x y)) (row : List Value) :
    body.fixed ctx a x row = body.fixed ctx b y row := by
  simp only [ExpressionBody.fixed, Occurrences.admits_agrees _ _ all,
    Occurrences.onlyRankings_agrees _ _ all]

/-- Source agreement preserves the input rows of every structural occurrence.
Induct over its children and siblings. For each table function, the databases
also agree on the sources that precede it. -/
theorem Occurrences.checkReads_agrees (t : Occurrences) (own : t.All (Query.Agrees a b x y))
    (test : EvalContext → List Expr → List (List Value) → Bool) (ctx : EvalContext)
    (lower : List EvalContext) (outer : Option (List Value)) :
    t.checkReads a x test ctx lower outer = t.checkReads b y test ctx lower outer := by
  induction t generalizing ctx lower outer with
  | nil => rfl
  | cons q cs ss children siblings =>
    obtain ⟨hq, hc, hs⟩ := own
    have prior (i : Nat) (uses) (seed) :=
      q.joinOccurrences_agrees ctx (q.sources.take i)
        (fun j hj => hq j (List.mem_of_mem_take hj)) uses seed
    simp only [checkReads, cs.run_agrees (lower.headD ctx) hc cs.sample _ (some lower.tail),
      q.joinOccurrences_agrees ctx q.sources hq, prior,
      children hc, siblings hs]

/-- The scan allowance uses only the single table that the query reads. Source
agreement gives that table, including its values and declared collation. -/
private theorem spelling_agrees (q : Query) (own : Query.Agrees a b x y q)
    (r : ExpressionReader) : q.scanSpelling a r = q.scanSpelling b r := by
  unfold Query.scanSpelling
  congr 1
  split <;> try rfl
  rename_i pos _ _ hs _ _
  have eq := own ⟨.inner, .table pos, none⟩ (by simp [hs])
  change a.table pos = b.table pos at eq
  rw [eq]

/-- At every remaining depth, the same descriptor tests the same normalized keys.
Apply the sample stack equality, the fixed-observation test and structural agreement. -/
theorem ExpressionRoot.checkBodies_agree {q : Query} (p : ExpressionRoot q) (ctx : EvalContext)
    (subs : ∀ t ∈ p.subs, Query.Agrees a b x y t) (sample old : Bool) (n : Nat) :
    p.checkBodies ctx a x sample old n = p.checkBodies ctx b y sample old n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext c es rows
    simp only [checkBodies]
    apply all_congr_mem
    intro body mem
    have all := p.body_all _ subs body mem
    simp only [p.sampleLevels_agree ctx subs, fixed_agrees _ _ all, spelling_agrees _ all.1, ih,
      body.tree.admits_agrees _ all, body.tree.checkReads_agrees all]

end Belay.Sqlite.Model.Resolved
