module

public import Belay.Sqlite.Model.Query.RowOrder
public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ConcatListingLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStructureLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedListingLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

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

/-! The readings supplied by a single level of an expression table. -/

/-- At a depth below all descriptors there is only one permitted stack. Induct on the depth. -/
private theorem blocked_levels {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) {n : Nat} {ls rs : List EvalContext}
    (blocked : ∀ b ∈ p.expansion.bodies, n ≤ b.height)
    (l : p.PermittedLevels base db initial n ls)
    (r : p.PermittedLevels base db initial n rs) : ls = rs := by
  induction n generalizing ls rs with
  | zero => exact l.trans r.symm
  | succ n ih =>
    obtain ⟨ls, f, hl, hf, _, rfl⟩ := l
    obtain ⟨rs, g, hr, hg, _, rfl⟩ := r
    obtain rfl := ih (fun b hb => Nat.le_of_succ_le (blocked b hb)) hl hr
    suffices f = g by cases this; rfl
    funext i row
    by_cases hit : ∃ b ∈ p.expansion.bodies, b.index = i
    · obtain ⟨b, hb, rfl⟩ := hit
      have tooHigh : ls.length ≤ b.height := (p.permitted_length hl) ▸ blocked b hb
      exact (ite_eq_left tooHigh ▸ (hf.2 b hb row).2).trans
        (ite_eq_left tooHigh ▸ (hg.2 b hb row).2).symm
    · have miss : ∀ b ∈ p.expansion.bodies, b.index ≠ i := fun b hb eq => hit ⟨b,hb,eq⟩
      exact (hf.1 i miss row).trans (hg.1 i miss row).symm

/-- Adding a context above a descriptor preserves its meaning. The drop removes this context. -/
private theorem meaning_cons {b : ExpressionBody} {ls : List EvalContext} (c : EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value))
    (fits : b.height < ls.length) : b.meaning (c :: ls) db initial key =
    b.meaning ls db initial key := by
  unfold ExpressionBody.meaning
  have shift : (c :: ls).length - (b.height + 1) = ls.length - (b.height + 1) + 1 := by
    simp; omega
  rw [shift, List.drop_succ_cons]
  split <;> first | rfl | apply ND.ext
  intro rank
  simp [fits, Nat.lt_trans fits (Nat.lt_succ_self _)]

/-- Once all descriptors fit, adding a context preserves the permitted lookups. Each body
selects the same suffix. -/
private theorem reads_cons {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) {ls : List EvalContext} (c : EvalContext)
    (fits : ∀ b ∈ p.expansion.bodies, b.height < ls.length)
    (f : Nat → List Value → SubqueryRun) :
    p.PermittedReads db initial (c :: ls) f ↔ p.PermittedReads db initial ls f := by
  unfold ExpressionRoot.PermittedReads
  apply and_congr_right
  intro _
  apply forall_congr'
  intro b
  apply forall_congr'
  intro mem
  have fit := fits b mem
  simp [Nat.not_le_of_lt fit, Nat.not_le_of_lt (Nat.lt_trans fit (Nat.lt_succ_self _)),
    meaning_cons c db initial _ fit]

/-- Once all descriptors fit, adding any prefix preserves the permitted lookups. Apply the
one-context law to each element. -/
private theorem reads_append {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) {ls : List EvalContext} (prefix_ : List EvalContext)
    (fits : ∀ b ∈ p.expansion.bodies, b.height < ls.length)
    (f : Nat → List Value → SubqueryRun) :
    p.PermittedReads db initial (prefix_ ++ ls) f ↔ p.PermittedReads db initial ls f := by
  induction prefix_ with
  | nil => rfl
  | cons c cs ih =>
    exact (reads_cons p db initial c (fun b hb => by
      have := fits b hb; simp; omega) f).trans ih

/-- If all descriptors have one height and the lower stack is permitted there, every higher
permitted stack repeats one permitted lookup above it. Conversely every such lookup
supplies the higher stack. Induct on the extra depth and apply coherence to every known
index. -/
theorem ExpressionRoot.single_level_iff {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) {h : Nat} {lower : List EvalContext}
    (same : ∀ b ∈ p.expansion.bodies, b.height = h)
    (permitted : p.PermittedLevels base db initial h lower)
    (extra : Nat) (ls : List EvalContext) :
    p.PermittedLevels base db initial (h + 1 + extra) ls ↔ ∃ f,
      p.PermittedReads db initial lower f ∧
        ls = List.replicate (extra + 1) {base with aggregates := [], subqueries := f} ++ lower := by
  have fit (b) (hb : b ∈ p.expansion.bodies) : b.height < lower.length := by
    rw [same b hb, p.permitted_length permitted]; omega
  induction extra generalizing ls with
  | zero =>
    constructor
    · rintro ⟨old, f, ok, reads, _, rfl⟩
      obtain rfl := blocked_levels p base db initial
        (fun b hb => Nat.le_of_eq (same b hb).symm) ok permitted
      exact ⟨f, reads, rfl⟩
    · rintro ⟨f, reads, rfl⟩
      refine ⟨lower, f, permitted, reads, ?_, rfl⟩
      intro b hb lt
      exact (Nat.lt_irrefl _ (same b hb ▸ lt)).elim
  | succ extra ih =>
    constructor
    · rintro ⟨old, f, ok, reads, coh, rfl⟩
      obtain ⟨g, allowed, rfl⟩ := (ih old).mp ok
      have eq : f = g := by
        funext i row
        by_cases hit : ∃ b ∈ p.expansion.bodies, b.index = i
        · obtain ⟨b,hb,rfl⟩ := hit
          exact coh b hb (by change b.height < h + 1 + extra; rw [same b hb]; omega) row
        · have miss : ∀ b ∈ p.expansion.bodies, b.index ≠ i := fun b hb eq => hit ⟨b,hb,eq⟩
          exact (reads.1 i miss row).trans (allowed.1 i miss row).symm
      cases eq
      exact ⟨f, allowed, rfl⟩
    · rintro ⟨f, allowed, rfl⟩
      let old := List.replicate (extra+1) {base with aggregates := [], subqueries := f} ++ lower
      refine ⟨old, f, (ih old).mpr ⟨f, allowed, rfl⟩,
        (reads_append p db initial _ fit f).mpr allowed, fun _ _ _ _ => rfl, rfl⟩

/-! Possible first rows and rankings for scalar reads. -/

/-- Each listed order permutes each tie group separately and keeps the group order.
Conversely all such arrangements occur. Induct on the groups. -/
theorem mem_groupOrders {α : Type} (gs : List (List α)) (rows : List α) :
    rows ∈ groupOrders gs ↔ Ranked.arrange (gs.map Bag.ofList) rows := by
  induction gs generalizing rows with
  | nil => simp [groupOrders]
  | cons g gs ih =>
    simp only [groupOrders, List.map_cons, List.mem_flatMap, List.mem_map, ih,
      mem_permutationsOf, Ranked.arrange_cons_apply, Bag.arrange_ofList_iff]
    constructor <;> rintro ⟨x, hx, xs, hs, eq⟩ <;> exact ⟨x, hx, xs, hs, eq.symm⟩

/-- When the stack length is the body height plus one, a successful fixed-ranking test
lists precisely the arrangements of the body meaning on its enclosing key. Select the
singleton forest at the supplied depth, then enumerate the permutations of each group. -/
theorem ExpressionBody.fixedInputs_iff (b : ExpressionBody) (lower : List EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value)) (fuel : Nat)
    (depth : lower.length = b.height + 1) {inputs : List (List (List Value))}
    (listed : b.fixedInputs lower db initial key fuel = some inputs) (rows : List (List Value)) :
    rows ∈ inputs ↔ ∃ rank, b.meaning lower db initial key rank ∧ rank.arrange rows := by
  cases lower with
  | nil => contradiction
  | cons ctx tail =>
    simp only [fixedInputs] at listed
    obtain ⟨rs, fixed, listed⟩ := Option.bind_eq_some_iff.mp listed
    split at listed <;> try contradiction
    rename_i rank
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp listed
    cases eq
    have unique := b.tree.meanings_of_onlyRankings ctx db initial _ fixed
    have body (r) : b.meaning (ctx :: tail) db initial key r ↔ rank = r := by
      have selected := congrFun unique [r]
      have h : b.meaning (ctx :: tail) db initial key r ↔
          ((b.tree.meanings ctx db initial (some (key.getD [])) (some tail)).mapM id : ND _)
            [r] := by
        simp only [ExpressionBody.meaning, depth, Nat.sub_self, List.drop_zero,
          Nat.lt_succ_self, true_and, Occurrences.meanings,
          List.mem_singleton, exists_eq_left, select_cons_iff, List.mapM_nil, ND.pure_apply,
          id_eq, List.cons.injEq]
        simp
        constructor
        · exact fun h => ⟨_, rfl, h⟩
        · rintro ⟨_, rfl, h⟩
          exact h
      rw [selected] at h
      simpa [ND.pure_apply, eq_comm] using h
    simp only [body, exists_eq_left', mem_groupOrders, List.map_map]
    have same : ∀ g : Bag (List Value), (Bag.ofList ∘ Bag.sample rowOrder) g = g :=
      Bag.ofList_sample rowOrder
    simp [List.map_congr_left (fun g _ => same g)]

/-- Suppose the root has one descriptor, its height is below the number of subqueries,
and the total-read check passes. Suppose that on every lower stack and lookup the root
occurrences permit the given ranking exactly when the lookup satisfies the given property.
Then the root permits the ranking exactly when some permitted lookup at the descriptor
height satisfies the property.
Use the sample below the active height, then repeat the chosen context above it. -/
theorem ExpressionRoot.single_leaf_iff {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) {b : ExpressionBody}
    (one : p.expansion.bodies = [b]) (fits : b.height < p.subs.length)
    (total : p.totalReads base db initial = true) (rank : Ranked (List Value))
    (P : (Nat → List Value → SubqueryRun) → Prop)
    (leaf : ∀ f below, (∃ m ∈ p.tree.meanings {base with subqueries := f} db initial none
      (some below), m rank) ↔ P f) :
    p.meaning base db initial rank ↔ ∃ f,
      p.PermittedReads db initial (p.levels base db initial [] b.height) f ∧ P f := by
  let lower := p.levels base db initial [] b.height
  have good := p.permitted_levels base db initial [] b.height (ExpressionTable.valid_nil ..)
    (p.readsSucceed_of_total base db initial total [] (ExpressionTable.valid_nil ..))
  let extra := p.subs.length - (b.height + 1)
  have size : p.subs.length = b.height + 1 + extra := by dsimp [extra]; omega
  have levels := p.single_level_iff base db initial (h := b.height) (lower := lower)
    (by simp [one]) good extra
  simp only [meaning, one, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    size, levels]
  constructor
  · rintro ⟨_, ⟨f, allowed, rfl⟩, h⟩
    exact ⟨f, allowed, (leaf f _).mp (by simpa [List.replicate_succ] using h)⟩
  · rintro ⟨f, allowed, h⟩
    refine ⟨_, ⟨f, allowed, rfl⟩, ?_⟩
    simpa [List.replicate_succ] using (leaf f (List.replicate extra
      {base with aggregates := [], subqueries := f} ++ lower)).mpr h

end Belay.Sqlite.Model.Resolved
