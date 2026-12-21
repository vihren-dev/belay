module

public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Expressions.StructureLaws
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionReadLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStructureLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedCheckLaws
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! Relate a root readiness decision to its expression run. -/

namespace Belay.Sqlite.Model.Resolved

/-- If all descriptor reads succeed at their checked heights, every statement-level
read has no fault on any row. Every descriptor fits below the statement depth. An unknown
index gives the empty successful lookup. -/
private theorem quiet_top {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p)
    (safe : p.ReadsSucceed base db initial t) :
    (p.withTable base db initial t p.subs.length).Quiet := by
  rw [EvalContext.quiet_iff]
  intro i row
  cases h : p.subs.length with
  | zero =>
    rw [show (p.withTable base db initial t 0).subqueries i row = _ from
      EvalContext.plain_subqueries base.clock i row]
  | succ n =>
    rw [p.withTable_succ]
    by_cases hit : ∃ a ∈ p.expansion.bodies, a.index = i
    · obtain ⟨a, ha, rfl⟩ := hit
      rw [p.read_depth_eq base db initial t n a.height a.index row (fun d hd same => by
        rw [p.body_eq hd ha same]
        have := (p.checked a ha).2.2.1
        exact ⟨by omega, Nat.le_refl _⟩)]
      exact safe a ha row
    · have miss := p.withTable_absent base db initial t (n+1) i row
          (fun a ha h => hit ⟨a, ha, h⟩)
      rw [p.withTable_succ] at miss
      rw [miss]

/-- For any root, context and database pair, suppose {name}`ExpressionRoot.readiness` gives
an ending other than {name}`RunEnd.may`. Every valid certificate gives a result with that
ending. If the ending is {name}`RunEnd.done`, the result has a ranking. An absent or uncertain
answer imposes no condition. Use the structural readiness law, the derived-source skip,
or the total-leaf guarantee in the table context. -/
theorem ExpressionRoot.readiness_run {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) {e : RunEnd}
    (answered : p.readiness base db initial = some e) (known : e ≠ .may)
    (c : p.Cert) (valid : p.Valid base db initial c) :
    ∃ r, p.run base db initial c = some r ∧ r.ending = e ∧ (e = .done → r.hasRanking = true) := by
  unfold readiness at answered
  split at answered
  · rename_i plain
    obtain ⟨r, _, step⟩ := Option.bind_eq_some_iff.mp answered
    by_cases cs : r.children = p.expansion.children
    · simp [cs, guard] at step
      cases r with
      | mk subs children linked clean =>
        change children = p.expansion.children at cs
        subst children
        let r : LinkedRoot q := ⟨subs, p.expansion.children, linked, clean⟩
        have runs : p.run base db initial c = r.run base db initial c.1 := by
          simp only [run, plain, ↓reduceIte]; rfl
        rw [runs]
        apply r.readiness_run base db initial step known
        have good := valid.2
        rw [runs] at good
        intro o mem x hx
        rw [r.run_singleton, List.mem_singleton] at mem
        subst o
        change r.run base db initial c.1 = some x at hx
        simpa [hx] using good
    · simp [guard, cs, failure, bind, Option.bind] at step
  · rename_i table
    let ctx := p.withTable base db initial c.2 p.subs.length
    have params : ctx.parameters = base.parameters := by
      cases h : p.subs.length <;>
        simp [ctx, withTable, levels, h, subqueryContext]
    let below := (p.levels base db initial c.2 p.subs.length).tail
    have runs : p.run base db initial c =
        (p.tree.run ctx db initial c.1 none (some below)).head?.join := by
      simp only [run, table]
      rfl
    have guaranteed : e.Guarantees (p.run base db initial c) := by
      rw [runs]
      split at answered
      · rename_i skip
        obtain ⟨simple, skip⟩ := Bool.and_eq_true_iff.mp skip
        have single := Option.isNone_iff_eq_none.mp simple
        have skips : q.skipsDerived ctx = true := by simpa [Query.skipsDerived, params] using skip
        cases answered
        simp only [tree, Occurrences.run, List.head?_cons, Option.join_some]
        split
        · simp [Query.runBlockOccurrences, skips, RunEnd.Guarantees]
        · grind
      · split at answered
        · rename_i ok
          cases answered
          obtain ⟨⟨total, leaf⟩, test⟩ := (by simpa only [Bool.and_eq_true, beq_iff_eq] using ok :
            (p.totalReads base db initial = true ∧ p.expansion.children = .nil) ∧ _)
          have single := test
          simp only [Query.totalLeaf, Bool.and_eq_true, Option.isNone_iff_eq_none] at single
          simp only [tree, Occurrences.run, List.head?_cons, Option.join_some]
          split
          · simp only [leaf, Occurrences.queries, List.zip_nil_left]
            apply Query.totalLeaf_guarantees ctx db initial q _ _ _ rfl
              (p.withTable_certain base db initial c.2 p.subs.length)
              (fun i _ row =>
                (EvalContext.quiet_iff (p.withTable base db initial c.2 p.subs.length)).mp
                  (quiet_top p base db initial c.2
                    (p.readsSucceed_of_total base db initial total c.2 valid.1)) i row)
            rwa [params]
          · grind
        · split at answered <;> grind
    obtain ⟨r, ran, law⟩ := guaranteed
    have good := valid.2
    rw [ran] at good
    exact ⟨r, ran, law good⟩

/-! Structural witnesses give completeness for roots with no expression readers. -/

open Bags

/-- For one occurrence with any children and context stack, every ranking its clauses
permit has a structural certificate. When the run exists, its choices are valid. When
it also has a ranking, it gives the permitted ranking. Apply {name}`Occurrences.complete`
to the singleton list of requested rankings. -/
theorem Occurrences.complete_head {q cs} (ctx : EvalContext) (db : Database)
    (initial : Option Database) (outer : Option (List Value)) (below : Option (List EvalContext))
    {rank : Ranked (List Value)}
    (allowed : ∃ m ∈ (Occurrences.cons q cs .nil).meanings ctx db initial outer below, m rank) :
    ∃ c, represents (((Occurrences.cons q cs .nil).run ctx db initial c outer below).head?.join)
      rank := by
  obtain ⟨m, hm, sel⟩ := allowed
  let tree := Occurrences.cons q cs .nil
  have selected : ((tree.meanings ctx db initial outer below).mapM id : ND _) [rank] := by
    apply (select_cons_iff ..).mpr
    simp only [Occurrences.meanings, List.mem_singleton] at hm
    subst m
    exact ⟨rank, [], rfl, sel, rfl⟩
  obtain ⟨c, ok⟩ := tree.complete ctx db initial outer [rank] selected
  obtain ⟨r, _, eqs, rep, _⟩ := (select_cons_iff ..).mp ok
  cases eqs
  exact ⟨c, rep⟩

/-- If readiness gives a successful ending, every valid certificate gives a ranking and
ends successfully. Specialize {name}`ExpressionRoot.readiness_run` to {name}`RunEnd.done`. -/
theorem ExpressionRoot.allSucceed_of_readiness {q : Query} (p : ExpressionRoot q)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (ready : p.readiness base db initial = some .done) : p.AllSucceed base db initial := by
  intro c valid
  obtain ⟨r, ran, done_, ranked⟩ := p.readiness_run base db initial ready (by intro h; cases h) c valid
  exact ⟨r, ran, ranked rfl, done_⟩

/-- Suppose the root has no expression bodies, the context has no aggregate values,
and every valid certificate succeeds. Every permitted ranking has a valid certificate. The run
ends successfully and gives exactly the requested ranking. Apply
{name}`Occurrences.complete_head` with an empty expression table.
Its structural choices are valid even before applying success. -/
theorem ExpressionRoot.complete_without_readers {q : Query} (p : ExpressionRoot q)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (plain : p.expansion.bodies = []) (fresh : base.aggregates = [])
    (succeeds : p.AllSucceed base db initial) {rank : Ranked (List Value)}
    (allowed : p.meaning base db initial rank) :
    ∃ c r, p.Valid base db initial c ∧ p.run base db initial c = some r ∧
      r.ending = .done ∧ r.hasRanking = true ∧ r.ranked = rank := by
  simp only [meaning, plain, fresh, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at allowed
  obtain ⟨a, picked⟩ := Occurrences.complete_head base db initial none none allowed
  let c : p.Cert := (a, [])
  have represented : represents (p.run base db initial c) rank := by
    rw [p.run_without_readers base db initial c plain fresh]
    exact picked
  have valid : p.Valid base db initial c := ⟨ExpressionTable.valid_nil ..,
    by rw [Option.all_eq_true]; exact fun r hr => (represented r hr).1⟩
  obtain ⟨r, ran, ranked, done_⟩ := succeeds c valid
  exact ⟨c, r, valid, ran, done_, ranked, (represented r ran).2 ranked⟩

end Belay.Sqlite.Model.Resolved
