module

import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ConcatListingLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext
public import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! The meaning of inputs to expression bodies with no children. -/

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

/-- When its height fits the supplied stack, an independent descriptor has one input on
every enclosing row.
Every other index gives empty rows. Its chosen rows must arrange a permitted body ranking.
Conversely each such arrangement defines a permitted lookup. Unfold the read relation
at the descriptor and at unknown indices. -/
theorem ExpressionRoot.independent_reads_iff {q : Query} (p : ExpressionRoot q)
    (db : Database) (initial : Option Database) (lower : List EvalContext) {b : ExpressionBody}
    (one : p.expansion.bodies = [b]) (height : b.height < lower.length) (indep : b.lowest = none)
    (f : Nat → List Value → SubqueryRun) :
    p.PermittedReads db initial lower f ↔ ∃ rows,
      (∃ rank, b.meaning lower db initial none rank ∧ rank.arrange rows) ∧
        f = independentInput b.index rows := by
  constructor
  · intro h
    have mem : b ∈ p.expansion.bodies := one ▸ List.mem_cons_self
    obtain ⟨same, allowed⟩ := h.2 b mem []
    simp [Nat.not_le_of_lt height, ExpressionBody.cells, indep] at allowed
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
      simp [Nat.not_le_of_lt height, ExpressionBody.cells, indep]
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
    obtain ⟨rows, allowed, rfl⟩ :=
      (p.independent_reads_iff _ _ _ one (by simp [height]) indep f).mp reads
    exact ⟨rows, allowed, pick⟩
  · rintro ⟨rows, allowed, pick⟩
    refine ⟨_, ⟨_, independentInput b.index rows, rfl, ?_, ?_, rfl⟩, pick⟩
    · exact (p.independent_reads_iff _ _ _ one (by simp [height]) indep _).mpr ⟨rows, allowed, rfl⟩
    · intro other mem h
      exact (Nat.not_lt_zero _ h).elim

end Belay.Sqlite.Model.Resolved
