module

import all Belay.Sqlite.Model.Query.Calm.DirectReadiness
import all Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.SingleRanking
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.FixedOperands
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedCoverageLaws
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryJoins
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.BlockListable
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedCompoundReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedListingLaws
import all Belay.Sqlite.Model.Query.Steps.NestedReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.PairEndingLaws
import all Belay.Sqlite.Model.Query.Steps.SourceAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Calm.SingleRanking
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.SourceAgreementLaws

public section

set_option doc.verso true

/-! Preservation of linked query occurrences when the sources agree. -/

namespace Belay.Sqlite.Model.Resolved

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

end Belay.Sqlite.Model.Resolved
