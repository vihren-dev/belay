import SelectDerivedDemand
import SelectDerivedJoin
import SelectDerivedOverflow

set_option doc.verso true
set_option maxRecDepth 8192

namespace SelectDerivedCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved

/-- An inner query that finishes on the old source evaluator has a bound window and
a source free from faults. Inspect the window and both parts of the combined fault. -/
private theorem source_of_done (db : Database) (q : Query)
    (ended : ((EvalContext.statement [] db.raw [q]).subqueries 0 []).ending = .done) :
    ∃ src b, q.sourceAfter (.bound []) [] db.raw = some src ∧ src.fault = .none ∧
      q.bindWindow [] = some b := by
  rw [EvalContext.statement_one] at ended
  unfold Query.subqueryRun at ended
  split at ended <;> try contradiction
  rename_i src srcEq
  split at ended <;> try contradiction
  rename_i b bound
  refine ⟨src, b, srcEq, ?_, bound⟩
  dsimp only at ended
  split at ended <;> try contradiction
  split at ended <;> try contradiction
  cases s : src.fault <;> cases f : (b.settledRun (.bound []) src.rows (readsOrder := false)).fault
    <;>
    simp_all [Fault.join]

/-- Every valid run of a calm nonaggregate leaf on a faultless source succeeds when
its window binds. Its expressions cannot fail and it cannot accumulate an integer sum. -/
private theorem plain_leaf_done {ctx : EvalContext} {q b : Query} (src : SourceRows)
    (base : q.compound = none) (bound : q.bindWindow ctx.parameters = some b)
    (noAgg : q.aggregate = false) (plain : q.expressions.all (!·.any Expr.isFallibleCall))
    (clean : q.withoutExpressionSubqueries) (quiet : src.fault = .none) (c : BlockCertificate) :
    (q.run ctx src.rows c).blockEnding q src = .done := by
  obtain ⟨l, o, rfl⟩ := Query.bindWindow_some _ _ _ bound
  let b := {q with limit := l, offset := o, limitParameter := none, offsetParameter := none}
  have eq : b.expressions = q.expressions := rfl
  have faults (row : List Value) (_ : row ∈ [] :: src.rows) (e : Expr) (m : e ∈ b.expressions) :
      (e.evaluate ctx row).2 = .none :=
    Expr.fault_without_subqueries _ _ _ (by simpa using List.all_eq_true.mp plain e (eq ▸ m))
      (Bool.eq_false_iff.mpr (List.any_eq_false.mp ((Bool.not_eq_true' ..).mp clean) e (eq ▸ m)))
  change q.bindWindow _ = some b at bound
  have noOverflow : b.fails ctx src.rows c = false := by simp [Query.fails, b, noAgg]
  simp [Query.run, base, bound, QueryRun.blockEnding, quiet, noOverflow,
    b.mustFail_of_faultless ctx src.rows faults,
    b.mayFail_of_faultless ctx src.rows (eq ▸ plain) faults, Fault.join]

/-- When A17's inner run ends successfully and its aggregate stability condition holds,
a linked projection has definite readiness. The inner leaf has fixed source rows. For an
aggregate, every certified run succeeds by the stability premise. For a plain query the
absence of faults suffices. Apply the block overflow test on those rows. -/
theorem derived_ready {q : Query} {root : LinkedRoot derivedQuery} (db : Database)
    (link : derivedQuery.link? [q] = some root)
    (calm : (Resolved.Statement.query derivedQuery [q]).Calm)
    (ended : ((EvalContext.statement [] db.raw [q]).subqueries 0 []).ending = .done)
    {rows : List (List Value)} (stable : AggregateReturns q db rows) :
    root.readiness (EvalContext.statement [] db.raw [q]) db.raw none = some .done := by
  let ctx := EvalContext.statement [] db.raw [q]
  obtain ⟨kids, noKids, clean⟩ := derivedKids link
  obtain ⟨simple, base⟩ := noChildren noKids
  obtain ⟨src, b, old, quiet, bound⟩ := source_of_done db q ended
  let seed : SourceRows := {rows := [List.replicate q.outer .null], width := q.outer,
                            outer := List.replicate q.outer .null, fault := .none}
  have same := join_base_context (a := ctx) (b := EvalContext.bound []) db.raw none
    (fun row node h => by cases node <;> simp_all [Expr.namesSubquery, Expr.ReadsAgree, ctx,
      EvalContext.statement, statementContext, subqueryContext, EvalContext.bound,
        EvalContext.plain])
    q clean base seed
  have joined : q.joinOccurrences ctx db.raw none q.sources [] seed = some (.ok src) := by
    rw [q.joinOccurrences_plain ctx db.raw none _ _ base, same]
    have found : q.sources.foldlM (QuerySource.join (.bound []) db.raw none) seed = some src := by
      simpa [Query.sourceAfter, outerCells, seed] using old
    rw [found]; rfl
  have success (c : BlockCertificate) (valid : c.valid ctx q src.rows) :
      (q.run ctx src.rows c).blockEnding q src = .done := by
    cases agg : q.aggregate with
    | false =>
      exact plain_leaf_done src simple bound agg (calm.subquery_plain (by simp)) clean quiet c
    | true =>
      apply child_success db link ctx src seed agg rfl joined _ c valid
      intro c v
      obtain ⟨r, ran, end_, _⟩ := stable agg root link c v
      exact ⟨r, ran, end_⟩
  have ready := q.readiness_of_all_done simple src success
  unfold Query.readinessOn at ready
  have leaf : q.leafEnding ctx db.raw none seed = .done := by
    simp [Query.leafEnding, joined, ready,
      success {} (by simp [BlockCertificate.valid])]
  have end_ : (root.tree.endings ctx db.raw none none).head?.join = some .done := by
    change ((Occurrences.cons derivedQuery root.children .nil).endings ctx db.raw none
      none).head?.join = _
    rw [kids]
    have skip : q.skipsDerived ctx = false := by
      simp [Query.skipsDerived, show q.sources.any (·.source.isSubquery) = false by
        simpa [List.any_eq_false] using base]
    have child : (Occurrences.cons q .nil .nil).endings ctx db.raw none (some []) = [some .done] :=
      by
      simp [Occurrences.endings, simple, skip, show q.bindWindow ctx.parameters = some b from bound]
      exact leaf
    change ((Occurrences.cons q .nil .nil).endings ctx db.raw none (some [])).head?.join.bind _ = _
    rw [child]
    rfl
  obtain ⟨r, ran, law⟩ := root.tree.ending_guarantees ctx db.raw none none 0 end_ (by decide)
    root.tree.sample
  change root.run ctx db.raw none root.tree.sample = some r at ran
  have v := (Occurrences.valid_iff ..).mp (root.tree.valid_sample ctx db.raw none none)
  obtain ⟨ending, ranking⟩ := law (v _ (by rw [root.run_singleton]; exact List.mem_singleton_self _)
    r ran)
  simp [LinkedRoot.readiness, ran, ending, ranking rfl, end_, ctx] at *
end SelectDerivedCases
