module

public import Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Calm.OperandReadiness
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Steps.SourceOccurrenceAgreementLaws
import all Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.BlockDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.OccurrenceLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import all Belay.Sqlite.Model.Query.Steps.SourceOccurrenceAgreementLaws

public section

set_option doc.verso true

/-! Agreement on a finite set of reads for a stack of contexts. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- At every position in the two stacks, the contexts agree on this row. An index past
the end uses the supplied context. Use the same fallback on both sides. -/
def StackAgreesAt (base : EvalContext) (ls rs : List EvalContext) (row : List Value) : Prop :=
  ∀ j : Nat, (ls[j]?.getD base).AgreesAt (rs[j]?.getD base) row

/-- A context agrees with itself on every row and index. All five observations coincide. -/
theorem EvalContext.agreesAt_self (a : EvalContext) (row : List Value) : a.AgreesAt a row :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- At equal lengths, looking up every list position in order recovers the list.
Compare its length and each member with the original. -/
private theorem context_list (base : EvalContext) (xs : List EvalContext) (n : Nat)
    (len : n = xs.length) : (List.range n).map (fun i => xs[i]?.getD base) = xs := by
  subst n
  apply List.ext_getElem <;> simp_all

/-- Suppose a singleton meaning at the updated stack head permits a ranking with the
stack tail below it. Suppose the update preserves agreement on each row. There are finitely
many rows such that every stack of the same length that agrees on those rows still permits
the ranking at its updated head with its tail. Compare positions in the two stacks and apply
{name}`Occurrences.demand_meanings`. -/
theorem Occurrences.demand_head {q cs} (base : EvalContext) (db : Database)
    (initial : Option Database) (outer : Option (List Value)) (ls : List EvalContext)
    (update : EvalContext → EvalContext)
    (preserves : ∀ a b row, a.AgreesAt b row → (update a).AgreesAt (update b) row)
    {rank : Ranked (List Value)}
    (allowed : ∃ m ∈ (Occurrences.cons q cs .nil).meanings (update (ls.headD base))
      db initial outer (some ls.tail), m rank) :
    ∃ keys : List (List Value), ∀ rs : List EvalContext, rs.length = ls.length →
      (∀ row ∈ keys, StackAgreesAt base ls rs row) →
      ∃ m ∈ (Occurrences.cons q cs .nil).meanings (update (rs.headD base))
        db initial outer (some rs.tail), m rank := by
  let ctx (rs : List EvalContext) : Option Nat → EvalContext
    | none => update (rs.headD base)
    | some j => rs.tail[j]?.getD base
  let idx := (List.range ls.tail.length).map some
  have recover (rs : List EvalContext) (eq : rs.length = ls.length) :
      idx.map (ctx rs) = rs.tail := by
    simpa only [idx, List.map_map, Function.comp_def, ctx] using
      context_list base rs.tail ls.tail.length (by simp [eq])
  let R := StackAgreesAt base ls
  let demand := fun row rs => R rs row
  have keep (s : Option Nat) (row : List Value) :
      FiniteDemand demand fun rs => (ctx ls s).AgreesAt (ctx rs s) row := by
    apply (FiniteDemand.key (agree := demand) row).imp
    intro rs h
    cases s with
    | none => exact preserves _ _ _ (by simpa [List.headD_eq_head?_getD, List.head?_eq_getElem?]
                                       using h 0)
    | some j => simpa [ctx, List.getElem?_tail] using h (j+1)
  let t := Occurrences.cons q cs .nil
  have sel : ((t.meanings (ctx ls none) db initial outer
      ((some idx).map (·.map (ctx ls)))).mapM id : ND _) [rank] := by
    rw [Option.map_some, recover ls rfl]
    obtain ⟨m, hm, ok⟩ := allowed
    simp only [meanings, List.mem_singleton] at hm
    subst m
    exact (select_cons_iff ..).mpr ⟨_, [], rfl, ok, rfl⟩
  obtain ⟨keys, works⟩ := t.demand_meanings (ctx ls) ctx keep db initial none outer (some idx) sel
  refine ⟨keys, fun rs len same => ?_⟩
  have picked := works rs same
  simp only [Option.map_some, recover rs len] at picked
  obtain ⟨_, _, eq, allowed, _⟩ := (select_cons_iff ..).mp picked
  cases eq
  exact ⟨_, List.mem_cons_self .., allowed⟩

/-- A permitted stack has one context for each positive depth and one at zero.
Induct on depth and count the new head. -/
theorem ExpressionRoot.permitted_length {q : Query} {p : ExpressionRoot q} {base : EvalContext}
    {db : Database} {initial : Option Database} {n : Nat} {ls : List EvalContext}
    (h : p.PermittedLevels base db initial n ls) : ls.length = n + 1 := by
  induction n generalizing ls with
  | zero => rw [show ls = [_] from h]; rfl
  | succ n ih =>
    obtain ⟨lower, _, good, _, _, rfl⟩ := h
    simp [ih good]

/-! Agreement of expression readers over two databases. -/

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
