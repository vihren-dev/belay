module

import Belay.Sqlite.Model.Expressions.EvaluationLaws
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
import all Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.ReadinessPermutationLaws
import all Belay.Sqlite.Model.Query.Calm.SumFreeOverflowLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryJoins
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.JoinBagsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedDemandLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRootLaws
public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid

public section

set_option doc.verso true

/-! A definite block ending determines the corresponding run on every valid choice. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every bound simple block with no sum, suppose all expressions are plain and
faultless on the test rows. A faultless source and valid group arrangements give a successful
ending. The sum-free law excludes overflow, and the fault tests exclude function errors. -/
theorem Query.blockEnding_of_faultless (ctx : EvalContext) (q bound : Query) (src : SourceRows)
    (c : BlockCertificate) (simple : q.compound = none)
    (binds : q.bindWindow ctx.parameters = some bound) (sum : bound.sumFree = true)
    (plain : bound.expressions.all (!·.any Expr.isFallibleCall) = true)
    (fault : ∀ row ∈ [] :: src.rows, ∀ e ∈ bound.expressions, (e.evaluate ctx row).2 = .none)
    (quiet : src.fault = .none) (valid : c.ArrangesGroups) :
    (q.run ctx src.rows c).blockEnding q src = .done := by
  have overflow := Query.fails_of_overflowOutcome
    (bound.overflowOutcome_of_sumFree (context := ctx) sum src.rows) valid
  simp [run, simple, binds, QueryRun.blockEnding, overflow, quiet,
    bound.mustFail_of_faultless ctx src.rows fault,
    bound.mayFail_of_faultless ctx src.rows plain fault, Fault.none_join]

/-- On any faultless source, a bound noncompound block that passes the safety test ends
successfully for every certificate with valid aggregate arrangements. The expression test
rules out faults on every row and the sum test rules out overflow in every order. -/
theorem Query.blockEnding_of_safe (ctx : EvalContext) (q bound : Query) (src : SourceRows)
    (c : BlockCertificate) (simple : q.compound = none)
    (binds : q.bindWindow ctx.parameters = some bound) (safe : bound.safeOnAnyRows = true)
    (quiet : src.fault = .none) (valid : c.ArrangesGroups) :
    (q.run ctx src.rows c).blockEnding q src = .done := by
  simp only [safeOnAnyRows, Bool.and_eq_true] at safe
  have expr := fun e h => Bool.and_eq_true_iff.mp (List.all_eq_true.mp safe.2 e h)
  have plain := List.all_eq_true.mpr (fun e h => (expr e h).1)
  have fault := fun row (_ : row ∈ [] :: src.rows) e h =>
    Expr.fault_without_subqueries ctx row e (by simpa using (expr e h).1)
      (by simpa using (expr e h).2)
  exact q.blockEnding_of_faultless ctx bound src c simple binds safe.1 plain fault quiet valid

/-- The optional result contains a result. If it is valid, its ending equals the given
ending. If that ending is successful, it also supplies a ranking. An invalid result
requires nothing further. -/
def RunEnd.Guarantees (e : RunEnd) (o : Option NestedResult) : Prop :=
  ∃ r, o = some r ∧ (r.valid = true → r.ending = e ∧ (e = .done → r.hasRanking = true))

/-- Suppose a noncompound query does not skip derived sources or take the early return
for a direct projection with an unbound window. If its leaf ending is definite, that
ending satisfies {name}`RunEnd.Guarantees` for the block run of each certificate with
no child occurrences. Block readiness fixes the ending on the joined rows. A successful
run must have bound its window. -/
theorem Query.leafEnding_guarantees (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q : Query) (seed : SourceRows) (c : BlockCertificate)
    (simple : q.compound = none) (read : q.skipsDerived ctx = false)
    (direct : ((q.bindWindow ctx.parameters).isNone && q.directProjection) = false)
    (known : q.leafEnding ctx db initial seed ≠ .may) :
    (q.leafEnding ctx db initial seed).Guarantees
      (q.runBlockOccurrences ctx db initial seed c fun _ => []) := by
  unfold leafEnding at known ⊢
  cases h : q.joinOccurrences ctx db initial q.sources [] seed with
  | none => simp [h] at known
  | some joined =>
    cases joined with
    | error _ => simp [h] at known
    | ok src =>
      simp only [h] at known ⊢
      split at known <;> try contradiction
      rename_i answered
      have ready : q.readinessOn ctx src ≠ .refused := by simpa [readinessOn] using answered
      simp [RunEnd.Guarantees, runBlockOccurrences, read, direct, h, answered]
      intro valid
      have v := BlockCertificate.arrangesGroups_of_valid
        ((BlockCertificate.valid_iff ..).mp (show c.valid ctx q src.rows = true from valid))
      refine ⟨q.sameEnding_of_readinessOn ready v, ?_⟩
      intro done_
      cases hb : q.bindWindow ctx.parameters with
      | some b => simp
      | none => simp [run, simple, hb, QueryRun.blockEnding] at done_

/-- Suppose a noncompound block has one derived source and a faultless seed. The block
does not skip its sources or take the early return for an unbound direct projection.
If the child ending satisfies {name}`RunEnd.Guarantees` for its result and
{name}`Query.singleSourceEnding` returns an ending, that ending satisfies
{name}`RunEnd.Guarantees` for the block run of every parent certificate on this child.
The successful branch reads arbitrary rows safely. The error branch uses the demand rule. -/
theorem Query.singleSource_guarantees (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q child : Query) (seed : SourceRows) (c : BlockCertificate)
    {kind : JoinKind} {i width : Nat} {cond : Option Expr}
    (from_ : q.sources = [⟨kind, .subquery i width, cond⟩]) (simple : q.compound = none)
    (quiet : seed.fault = .none) (read : q.skipsDerived ctx = false)
    (direct : ((q.bindWindow ctx.parameters).isNone && q.directProjection) = false)
    {ending e : RunEnd} {o : Option NestedResult} (childRun : ending.Guarantees o)
    (claimed : q.singleSourceEnding ctx child ending = some e) :
    e.Guarantees (q.runBlockOccurrences ctx db initial seed c fun _ => [(child, o)]) := by
  obtain ⟨r, rfl, validChild⟩ := childRun
  let src : SourceRows := { seed with
    rows := joinRows ctx seed.width seed.rows ⟨kind, .subquery i width, cond⟩ width
      r.groups.flatten seed.outer
    width := seed.width + width }
  have finish (v : r.valid = true) := validChild v
  cases h : q.derivedEnding child r.ending <;>
    simp [RunEnd.Guarantees, runBlockOccurrences, read, direct, from_, joinOccurrences, h]
  all_goals intro valid
  case done =>
    intro localValid
    have childFacts := finish valid
    have done_ : ending = .done := by
      rw [childFacts.1] at h
      by_cases bad : ending = .done
      · exact bad
      simp [derivedEnding, bad] at h
      split at h <;> contradiction
    subst ending
    unfold singleSourceEnding at claimed
    cases hb : q.bindWindow ctx.parameters with
    | none => simp [hb] at claimed
    | some bound =>
      simp only [hb, beq_self_eq_true, ↓reduceIte, bind, Option.bind] at claimed
      split at claimed <;> try contradiction
      rename_i safe
      cases claimed
      exact ⟨q.blockEnding_of_safe ctx bound src c simple hb safe quiet
        (BlockCertificate.arrangesGroups_of_valid ((BlockCertificate.valid_iff ..).mp localValid)),
        by simp [childFacts.2 rfl]⟩
  all_goals
    have facts := finish valid
    rw [facts.1] at h
    have nonzero : ending ≠ .done := by
      intro done_
      simp [done_, derivedEnding] at h
    simp [singleSourceEnding, nonzero, h] at claimed
    cases claimed
    simp

/-- Suppose a noncompound parent reads one derived source. It neither skips the source nor
reports a mismatch before reading it.
The child succeeds and gives the reference bag on each valid run. If block readiness
on the joined reference rows gives a definite ending, that ending satisfies
{name}`RunEnd.Guarantees` for each parent certificate.
Joining preserves permutations, so the block check decides the ending on the actual rows. -/
theorem Query.singleBag_guarantees (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q child : Query) (seed : SourceRows) (c : BlockCertificate)
    {kind : JoinKind} {i width : Nat} {cond : Option Expr}
    (from_ : q.sources = [⟨kind, .subquery i width, cond⟩]) (simple : q.compound = none)
    (read : q.skipsDerived ctx = false)
    (direct : ((q.bindWindow ctx.parameters).isNone && q.directProjection) = false)
    {o : Option NestedResult} (childRun : RunEnd.done.Guarantees o)
    (rows : List (List Value)) (bag : ∀ r, o = some r → r.valid → r.hasRanking →
      r.groups.flatten.Perm rows)
    (known : q.checkedBlockEnding ctx (QuerySource.derivedRows ctx
      ⟨kind, .subquery i width, cond⟩ width seed rows) ≠ .may) :
    (q.checkedBlockEnding ctx (QuerySource.derivedRows ctx
      ⟨kind, .subquery i width, cond⟩ width seed rows)).Guarantees
      (q.runBlockOccurrences ctx db initial seed c fun _ => [(child, o)]) := by
  obtain ⟨r, rfl, law⟩ := childRun
  let j : QuerySource := ⟨kind, .subquery i width, cond⟩
  let actual := j.derivedRows ctx width seed r.groups.flatten
  cases h : q.derivedEnding child r.ending <;>
    simp [RunEnd.Guarantees, runBlockOccurrences, read, direct, from_, joinOccurrences, h]
  all_goals intro valid
  all_goals obtain ⟨done_, rank⟩ := law valid
  all_goals try simp [derivedEnding, done_] at h
  have perm := joinRows_perm ctx seed.width j width seed.outer (.refl seed.rows)
    (bag r rfl valid (rank rfl))
  have eq : q.checkedBlockEnding ctx actual =
      q.checkedBlockEnding ctx (j.derivedRows ctx width seed rows) := by
    unfold checkedBlockEnding
    rw [q.readinessOn_perm ctx (a := actual) (b := j.derivedRows ctx width seed rows)
      simple perm rfl]
  intro localValid
  have ending := (q.blockEnding_of_checked (src := actual) (c := c)
    (BlockCertificate.arrangesGroups_of_valid ((BlockCertificate.valid_iff ..).mp localValid))
    (eq ▸ known)).trans eq
  refine ⟨ending, fun success => ?_⟩
  cases hb : q.bindWindow ctx.parameters with
  | none =>
    simp [run, simple, hb, QueryRun.blockEnding] at ending
    exact False.elim (RunEnd.noConfusion (ending.trans success))
  | some => simp [rank rfl]

end Belay.Sqlite.Model.Resolved
