module

public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
public import Belay.Sqlite.Model.Query.Steps.NestedRankLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! The forest laws specialize to one linked SELECT. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- If {name}`Query.readerRoot?` selects no root for the flat list in this context, the
database meaning permits exactly the rankings of this linked root.
Two expansions of the same list have identical children. -/
theorem LinkedRoot.queryMeaning_iff {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (rank : Ranked (List Value))
    (structural : q.readerRoot? root.subs ctx = none := by rfl) :
    q.meaning ctx db initial root.subs rank ↔ root.meaning ctx db initial rank := by
  rw [Query.meaning, structural]
  constructor
  · rintro ⟨other, same, allowed⟩
    cases root with
    | mk subs children linked clean =>
      cases other with
      | mk list cs aligned free =>
        cases same
        have eqs := (Occurrences.cons.inj (Option.some.inj (linked.symm.trans aligned))).2.1
        cases eqs
        exact allowed
  · exact fun h => ⟨root, rfl, h⟩

/-- The linked forest runs exactly its root at the top level, even on a failed lookup.
The sibling list of the root is empty. -/
theorem LinkedRoot.run_singleton {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : root.tree.Cert) :
    root.tree.run ctx db initial c none = [root.run ctx db initial c] := by
  simp only [run, Occurrences.run, List.head?_cons, Option.join_some]

/-- Selection of the root ranking is selection of the singleton ranking list in its forest.
Expand the head bind and the empty tail bind. -/
theorem LinkedRoot.select_iff {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (r : Ranked (List Value)) :
    root.meaning ctx db initial r ↔
      ((root.tree.meanings ctx db initial none).mapM id : ND _) [r] := by
  simp only [LinkedRoot.meaning, Occurrences.meanings, List.mem_singleton,
    select_cons_iff, List.mapM_nil, ND.pure_apply, id_eq, List.cons.injEq]
  simp
  constructor
  · exact fun h => ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, h⟩
    exact h

/-- The relation permits the ranking of every valid root run that supplies all its inputs.
The forest soundness law gives the singleton ranking. -/
theorem LinkedRoot.sound {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (c : root.tree.Cert) (r : NestedResult)
    (ran : root.run ctx db initial c = some r)
    (valid : root.tree.Valid ctx db initial c none) (inputs : r.hasRanking = true) :
    root.meaning ctx db initial r.ranked := by
  have v := valid _ (by rw [root.run_singleton]; exact List.mem_singleton_self _) r ran
  have good : (root.tree.run ctx db initial c none).all resultReady = true := by
    simp [root.run_singleton, ran, resultReady, inputs, v]
  have selected := root.tree.sound ctx db initial c none good
  apply (root.select_iff ..).mpr
  simpa [root.run_singleton, ran, resultRank] using selected

/-- If the meaning permits a ranking and each valid certificate has a successful run with
ranking inputs, some valid certificate has a successful run with exactly this ranking.
The forest completeness law selects the choices. Apply the premise to those choices. -/
theorem LinkedRoot.complete {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (rank : Ranked (List Value))
    (allowed : root.meaning ctx db initial rank)
    (succeeds : ∀ c, root.tree.Valid ctx db initial c none →
      ∃ r, root.run ctx db initial c = some r ∧ r.ending = .done ∧ r.hasRanking = true) :
    ∃ c r, root.tree.Valid ctx db initial c none ∧ root.run ctx db initial c = some r ∧
      r.ending = .done ∧ r.hasRanking = true ∧ r.ranked = rank := by
  obtain ⟨c, picked⟩ := root.tree.complete ctx db initial none [rank]
    ((root.select_iff ..).mp allowed)
  rw [root.run_singleton] at picked
  obtain ⟨_, _, eqs, rep, _⟩ := (select_cons_iff ..).mp picked
  cases eqs
  have v : root.tree.Valid ctx db initial c none := by
    intro o member r hr
    rw [root.run_singleton, List.mem_singleton] at member
    subst o
    exact (rep r hr).1
  obtain ⟨r, ran, done_, inputs⟩ := succeeds c v
  exact ⟨c, r, v, ran, done_, inputs, (rep r ran).2 inputs⟩

/-- The default rows arrange a permitted ranking whenever the default run supplies its
ranking inputs. Its choices pass by the sample law. Each selected group arranges its bag. -/
theorem LinkedRoot.sample {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (r : NestedResult)
    (ran : root.run ctx db initial root.tree.sample = some r) (inputs : r.hasRanking = true) :
    ∃ rank, root.meaning ctx db initial rank ∧ rank.arrange r.groups.flatten :=
  ⟨_, root.sound ctx db initial _ r ran
    ((Occurrences.valid_iff ..).mp (root.tree.valid_sample ctx db initial none)) inputs,
    Ranked.arrange_map_ofList _⟩

/-! The executable check certifies a ranking of the linked root. -/

/-- If a linked certificate passes, the meaning permits a ranking with the requested
canonical form. Apply soundness to the result that passed the Boolean check. -/
theorem LinkedRoot.check_sound {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : root.tree.Cert)
    (wanted : Ranked (List Value)) (checked : root.check ctx db initial c wanted = true) :
    ∃ rank, root.meaning ctx db initial rank ∧ rank.canon = wanted.canon := by
  unfold check at checked
  cases ran : root.run ctx db initial c with
  | none => simp [ran] at checked
  | some r =>
    simp [ran, Bool.and_eq_true] at checked
    have valid : root.tree.Valid ctx db initial c none := by
      intro o member x hx
      rw [root.run_singleton, List.mem_singleton] at member
      subst o
      rw [ran, Option.mem_some_iff] at hx
      subst x
      exact checked.1.1.1
    exact ⟨_, root.sound ctx db initial c r ran valid checked.1.1.2, checked.2⟩

/-- If every valid certificate supplies a successful ranking, then each permitted ranking
has a certificate that passes its check. Completeness gives the certificate and its exact
ranking. Its canonical form therefore passes the equality test. -/
theorem LinkedRoot.check_complete {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (rank : Ranked (List Value))
    (allowed : root.meaning ctx db initial rank)
    (succeeds : ∀ c, root.tree.Valid ctx db initial c none →
      ∃ r, root.run ctx db initial c = some r ∧ r.ending = .done ∧ r.hasRanking = true) :
    ∃ c, root.check ctx db initial c rank = true := by
  obtain ⟨c, r, valid, ran, done_, inputs, rfl⟩ :=
    root.complete ctx db initial rank allowed succeeds
  have v := valid _ (by rw [root.run_singleton]; exact List.mem_singleton_self _) r ran
  exact ⟨c, by simp [check, ran, done_, inputs, v, NestedResult.ranked]⟩

/-! The linked meaning of a leaf query equals the block meaning on its source rows. -/

/-- A noncompound block with base sources has no child indices. Inspect each source of
the block. Only a derived source contributes an index. -/
theorem Query.childIndices_base {q : Query} (simple : q.compound = none)
    (base : q.sources.all (!·.source.isSubquery) = true) : q.childIndices = [] := by
  simp only [childIndices, simple, List.filterMap_eq_nil_iff]
  intro j hj
  have b := List.all_eq_true.mp base j hj
  cases h : j.source <;> simp_all [Source.isSubquery]

/-- On a linked block with base sources, the ranking relation is exactly the block meaning
on the source rows. The block expands to a leaf. Its source fold permits precisely the
bag of the ordinary source rows. -/
theorem LinkedRoot.meaningOn_iff {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (simple : q.compound = none)
    (base : q.sources.all (!·.source.isSubquery) = true) {src : SourceRows}
    (found : q.source ctx db initial = some src) (r : Ranked (List Value)) :
    root.meaning ctx db initial r ↔ q.meaningOn ctx (Bag.ofList src.rows) r := by
  have linked := root.linked
  rw [q.expand?_leaf _ (Query.childIndices_base simple base)] at linked
  have leaf := (Occurrences.cons.inj (Option.some.inj linked)).2.1
  let seed : SourceRows := { rows := [[]], width := 0, fault := .none }
  have joined : q.joinOccurrences ctx db initial q.sources [] seed = some (.ok src) := by
    rw [q.joinOccurrences_plain ctx db initial _ _ base]
    change (q.source ctx db initial).map Except.ok = _
    rw [found]
    rfl
  have join := q.joinMeanings_iff ctx db initial q.sources [] [] seed src rfl joined
  have noSkip : q.skipsDerived ctx = false := by
    have e : q.sources.any (·.source.isSubquery) = false := by simpa [List.any_eq_false] using base
    simp [Query.skipsDerived, e]
  simp [LinkedRoot.meaning, ← leaf, Occurrences.meanings, simple,
    Query.blockOccurrenceMeaning, noSkip, ND.bind_apply]
  change (∃ s, joinMeanings ctx db initial q.sources [] seed.toBag s ∧ q.meaningOn ctx s.rows r) ↔ _
  simp only [join]
  constructor
  · rintro ⟨_, rfl, h⟩
    exact h
  · exact fun h => ⟨_, rfl, h⟩

/-- For a block over base sources with an expression-free query list, assume that
{name}`Query.readerRoot?` selects no root in the given context. The whole query permits precisely
the rankings of the block on its source rows. Each linked root expands to the same leaf.
The leaf supplies a witness in the converse direction. -/
theorem Query.meaning_iff {context : EvalContext} {query : Query} {database : Database}
    {initial : Option Database} {subs : List Query} (simple : query.compound = none)
    (base : query.sources.all (!·.source.isSubquery) = true)
    (clean : (query :: subs).all Query.withoutExpressionSubqueries = true)
    {src : SourceRows} (found : query.source context database initial = some src)
    (rank : Ranked (List Value))
    (structural : query.readerRoot? subs context = none := by rfl) :
    query.meaning context database initial subs rank ↔
      query.meaningOn context (Bag.ofList src.rows) rank := by
  rw [meaning, structural]
  constructor
  · rintro ⟨root, _, h⟩
    exact (root.meaningOn_iff context database initial simple base found rank).mp h
  · let root : LinkedRoot query :=
      ⟨subs, .nil, query.expand?_leaf subs (childIndices_base simple base), clean⟩
    exact fun h => ⟨root, rfl,
      (root.meaningOn_iff context database initial simple base found rank).mpr h⟩

end Belay.Sqlite.Model.Resolved
