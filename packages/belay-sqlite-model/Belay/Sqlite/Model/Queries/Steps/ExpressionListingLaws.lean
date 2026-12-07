import Belay.Sqlite.Model.Queries.Steps.ConcatListing
import Belay.Sqlite.Model.Queries.Steps.NestedJoinLaws
import Belay.Sqlite.Model.Queries.Steps.ExpressionMeaning

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- At a noncompound leaf with a successful join and no source skip, the selected occurrence
permits exactly the block meaning on the joined rows. Empty children use no lower
contexts. The join law fixes the source bag. -/
theorem Occurrences.leaf_meaning_iff {q : Query} (ctx : EvalContext) (db : Database)
    (initial : Option Database) (outer : Option (List Value)) (below : Option (List EvalContext))
    (simple : q.compound = none) (read : q.skipsDerived ctx = false) {src : SourceRows}
    (found : let cells := outer.elim [] (outerCells q.outer)
      q.joinOccurrences ctx db initial q.sources [] ⟨[cells],cells.length,.none,cells⟩ =
        some (.ok src)) (rank : Ranked (List Value)) :
    (∃ m ∈ (cons q .nil .nil).meanings ctx db initial outer below, m rank) ↔
      q.meaningOn ctx (Bag.ofList src.rows) rank := by
  let cells := outer.elim [] (outerCells q.outer)
  let seed : SourceRows := ⟨[cells],cells.length,.none,cells⟩
  have join : joinMeanings ctx db initial q.sources [] seed.toBag = pure src.toBag :=
    ND.ext (q.joinMeanings_iff ctx db initial q.sources [] [] seed src rfl found)
  have leaf (children : List (ND (Ranked (List Value)))) (empty : children = []) :
      q.blockOccurrenceMeaning ctx db initial seed.toBag children rank ↔
        q.meaningOn ctx (Bag.ofList src.rows) rank := by
    simp only [Query.blockOccurrenceMeaning, read, Bool.false_eq_true, ↓reduceIte, empty,
      List.mapM_nil, pure_bind, join]
    rfl
  simp only [meanings, simple, List.mem_singleton, exists_eq_left]
  apply leaf
  cases below with | none => rfl | some ls => cases ls <;> rfl

/-- At depth one, an independent descriptor has one input on every enclosing row.
Every other index gives empty rows. Its chosen rows must arrange a permitted body ranking.
Conversely each such arrangement defines a permitted lookup. Unfold the read relation
at the descriptor and at unknown indices. -/
theorem ExpressionRoot.independent_reads_iff {q : Query} (p : ExpressionRoot q)
    (db : Database) (initial : Option Database) (ctx : EvalContext) {b : ExpressionBody}
    (one : p.expansion.bodies = [b]) (height : b.height = 0) (indep : b.lowest = none)
    (f : Nat → List Value → SubqueryRun) :
    p.PermittedReads db initial [ctx] f ↔ ∃ rows,
      (∃ rank, b.meaning [ctx] db initial none rank ∧ rank.arrange rows) ∧
        f = independentInput b.index rows := by
  constructor
  · intro h
    have mem : b ∈ p.expansion.bodies := one ▸ List.mem_cons_self
    obtain ⟨same, allowed⟩ := h.2 b mem []
    simp [height, ExpressionBody.cells, indep] at allowed
    obtain ⟨rank, permitted, rows, arranged, value⟩ := allowed
    refine ⟨rows, ⟨rank, permitted, arranged⟩, ?_⟩
    funext i row
    by_cases eq : i = b.index
    · subst i
      rw [← same row (by simp [ExpressionBody.cells, indep]), value]
      simp [independentInput]
    · rw [h.1 i (by simpa [one] using Ne.symm eq)]
      simp [independentInput, eq]
  · rintro ⟨rows, ⟨rank, permitted, arranged⟩, rfl⟩
    constructor
    · intro i absent row
      simp [independentInput, Ne.symm (absent b (one ▸ List.mem_cons_self))]
    · intro other mem row
      obtain rfl := List.mem_singleton.mp (one ▸ mem)
      refine ⟨fun _ _ => rfl, ?_⟩
      simp [height, ExpressionBody.cells, indep]
      exact ⟨rank, permitted, rows, arranged, by simp [independentInput]⟩

/-- For a single independent descriptor at depth one, the root chooses one arrangement
from its body meaning. Each root occurrence uses that lookup, with the original aggregate
slots. Unfold the two levels and apply the read equivalence at the only successor. -/
theorem ExpressionRoot.independent_meaning_iff {q : Query} (p : ExpressionRoot q)
    (base : EvalContext) (db : Database) (initial : Option Database) {b : ExpressionBody}
    (one : p.expansion.bodies = [b]) (depth : p.subs.length = 1)
    (height : b.height = 0) (indep : b.lowest = none) (rank : Ranked (List Value)) :
    let zero := subqueryContext base.clock base.counters base.parameters db p.subs initial 0
    p.meaning base db initial rank ↔ ∃ rows,
      (∃ r, b.meaning [zero] db initial none r ∧ r.arrange rows) ∧
        ∃ m ∈ p.tree.meanings { base with subqueries := independentInput b.index rows }
          db initial none (some [zero]), m rank := by
  dsimp only
  simp only [meaning, one, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    depth]
  constructor
  · rintro ⟨_, ⟨lower, f, rfl, reads, _, rfl⟩, pick⟩
    obtain ⟨rows, allowed, rfl⟩ := (p.independent_reads_iff _ _ _ one height indep f).mp reads
    exact ⟨rows, allowed, pick⟩
  · rintro ⟨rows, allowed, pick⟩
    refine ⟨_, ⟨_, independentInput b.index rows, rfl, ?_, ?_, rfl⟩, pick⟩
    · exact (p.independent_reads_iff _ _ _ one height indep _).mpr ⟨rows, allowed, rfl⟩
    · intro other mem h
      exact (Nat.not_lt_zero _ h).elim

/-- Whenever the lister succeeds, membership in its list is equivalent to permission
for a ranking with that canonical form. A failed listing imposes no condition.
Reduce the independent body to its joined block, then apply block listing in each
permitted context of the root. -/
theorem ExpressionRoot.mem_listings_iff {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat)
    {rs : List (Ranked (List Value))} (listed : p.listings base db initial fuel = some rs)
    (r : Ranked (List Value)) :
    r ∈ rs ↔ ∃ s, p.meaning base db initial s ∧ s.canon = r := by
  unfold listings at listed
  split at listed <;> try contradiction
  rename_i b one
  obtain ⟨_, gates, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨bound, hb, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨inputs, found, listed⟩ := Option.bind_eq_some_iff.mp listed
  dsimp only at listed
  split at listed <;> try contradiction
  cases listed
  simp [guard, failure, Bool.and_eq_true] at gates
  obtain ⟨depth, height, indep, inner, outer, sources, simple, plain, dist⟩ := gates
  obtain ⟨bsimple, read, src, hj, exactInputs⟩ := b.query.concatInputs_iff _ _ _ _ _ _ found
  let zero := subqueryContext base.clock base.counters base.parameters db p.subs initial 0
  have body (s) : b.meaning [zero] db initial none s ↔
      b.query.meaningOn zero (Bag.ofList src.rows) s := by
    rw [ExpressionBody.meaning, height]
    change (0 < 1 ∧ ∃ m ∈ b.tree.meanings zero db initial (some []) (some []), m s) ↔ _
    simp only [ExpressionBody.tree, inner, Nat.zero_lt_succ, true_and]
    exact Occurrences.leaf_meaning_iff _ _ _ (some []) (some []) bsimple read hj s
  have root (ctx : EvalContext) (s) :
      (∃ m ∈ p.tree.meanings ctx db initial none (some [zero]), m s) ↔
        q.meaningOn ctx (Bag.ofList [[]]) s := by
    rw [ExpressionRoot.tree, outer]
    apply Occurrences.leaf_meaning_iff (src := ⟨[[]],0,.none,[]⟩) _ _ _ _ _ simple
    · simp [Query.skipsDerived, sources]
    · simp [sources, Query.joinOccurrences]
  have listable (ctx : EvalContext) : q.listableOn ctx [[]] = true := by
    simp [Query.listableOn, Query.headCertain, recordsCertain, recordsCertainOf, plain,
      Query.distinctRecordsCertain, dist]
  simp only [List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨rows, mem, chosen⟩
    let ctx := {base with subqueries := independentInput b.index rows}
    obtain ⟨s, allowed, canon⟩ := (Query.mem_possibleResults_iff_meaningOn
      (context := ctx) simple hb (listable ctx) r).mp chosen
    refine ⟨s, (p.independent_meaning_iff _ _ _ one depth height indep s).mpr ?_, canon⟩
    obtain ⟨t, ht, ha⟩ := (exactInputs rows).mp mem
    exact ⟨rows, ⟨t,(body t).mpr ht,ha⟩, (root ctx s).mpr allowed⟩
  · rintro ⟨s, permitted, rfl⟩
    obtain ⟨rows, bodyRows, allowed⟩ :=
      (p.independent_meaning_iff _ _ _ one depth height indep s).mp permitted
    obtain ⟨t, ht, ha⟩ := bodyRows
    let ctx := {base with subqueries := independentInput b.index rows}
    refine ⟨rows, (exactInputs rows).mpr ⟨t,(body t).mp ht,ha⟩, ?_⟩
    exact (Query.mem_possibleResults_iff_meaningOn (context := ctx) simple hb
      (listable {base with subqueries := independentInput b.index rows}) _).mpr
        ⟨s, (root _ s).mp allowed, rfl⟩

/-- A successful listing contains a ranking, including when that ranking has no rows.
The final guard tests the deduplicated list before returning it. -/
theorem ExpressionRoot.listings_ne_nil {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat)
    {rs : List (Ranked (List Value))} (listed : p.listings base db initial fuel = some rs) :
    rs ≠ [] := by
  unfold listings at listed
  split at listed <;> try contradiction
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h <;> try contradiction
  rename_i nonempty
  cases h
  exact fun empty => nonempty (List.isEmpty_iff.mpr empty)

end Belay.Sqlite.Model.Resolved
