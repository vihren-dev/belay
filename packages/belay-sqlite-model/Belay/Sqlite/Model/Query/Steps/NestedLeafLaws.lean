module

import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedCoverageLaws
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedCheckLaws
import all Belay.Sqlite.Model.Query.Steps.NestedDemandLaws
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRootLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Steps.SourceKind

public section

set_option doc.verso true

/-! The linked meaning of a leaf query equals the block meaning on its source rows. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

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
