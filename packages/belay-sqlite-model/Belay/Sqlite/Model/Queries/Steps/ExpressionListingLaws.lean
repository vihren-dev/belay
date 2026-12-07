import Belay.Sqlite.Model.Queries.Steps.ExpressionScalarListing
set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Whenever the lister succeeds, membership in its list is equivalent to permission
for a ranking with that canonical form. A failed listing imposes no condition.
Reduce the independent body to its joined block, then apply block listing in each
permitted context of the root. -/
private theorem ExpressionRoot.mem_concatListings_iff {q : Query} (p : ExpressionRoot q)
    (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat)
    {rs : List (Ranked (List Value))} (listed : p.concatListings base db initial fuel = some rs)
    (r : Ranked (List Value)) :
    r ∈ rs ↔ ∃ s, p.meaning base db initial s ∧ s.canon = r := by
  unfold concatListings at listed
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

/-- The independent scalar listing contains exactly the permitted canonical results.
Each body arrangement sets the shared lookup. Apply the block listing law in that context. -/
private theorem ExpressionRoot.mem_scalarListings_iff {q : Query} (p : ExpressionRoot q)
    (base : EvalContext) (db : Database) (initial : Option Database) (fuel : Nat)
    {rs : List (Ranked (List Value))} (listed : p.scalarListings base db initial fuel = some rs)
    (r : Ranked (List Value)) :
    r ∈ rs ↔ ∃ s, p.meaning base db initial s ∧ s.canon = r := by
  unfold scalarListings at listed
  split at listed <;> try contradiction
  rename_i b one
  obtain ⟨_, gates, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨bound, hb, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨inputs, found, listed⟩ := Option.bind_eq_some_iff.mp listed
  dsimp only at listed
  split at listed <;> try contradiction
  cases listed
  simp [guard, failure, Bool.and_eq_true] at gates
  obtain ⟨_, indep, fits, outer, sources, simple, plain, dist, total⟩ := gates
  let lower := p.levels base db initial [] b.height
  have length_ : lower.length = b.height + 1 := p.levels_length ..
  have meaning (s) : p.meaning base db initial s ↔ ∃ rows ∈ inputs,
      q.meaningOn {base with subqueries := independentInput b.index rows} (Bag.ofList [[]]) s := by
    rw [p.single_leaf_iff base db initial one fits total s
      (fun f => q.meaningOn {base with subqueries := f} (Bag.ofList [[]]) s) ?_]
    · have reads := p.independent_reads_iff db initial lower one (by omega) indep
      constructor
      · rintro ⟨f, hf, h⟩
        obtain ⟨rows, allowed, rfl⟩ := (reads f).mp hf
        exact ⟨rows, (b.fixedInputs_iff _ _ _ _ _ length_ found rows).mpr allowed, h⟩
      · rintro ⟨rows, mem, h⟩
        exact ⟨_, (reads _).mpr ⟨rows,
          (b.fixedInputs_iff _ _ _ _ _ length_ found rows).mp mem, rfl⟩, h⟩
    · intro f below
      rw [ExpressionRoot.tree, outer]
      apply Occurrences.leaf_meaning_iff (src := ⟨[[]],0,.none,[]⟩) _ _ _ _ _ simple
      · simp [Query.skipsDerived, sources]
      · simp [sources, Query.joinOccurrences]
  have listable (ctx : EvalContext) : q.listableOn ctx [[]] = true := by
    simp [Query.listableOn, Query.headCertain, recordsCertain, recordsCertainOf, plain,
      Query.distinctRecordsCertain, dist]
  simp only [List.mem_eraseDups, List.mem_flatMap, meaning]
  constructor
  · rintro ⟨rows, mem, h⟩
    obtain ⟨s, allowed, eq⟩ := (Query.mem_possibleResults_iff_meaningOn
      (context := {base with subqueries := independentInput b.index rows}) simple hb
      (listable {base with subqueries := independentInput b.index rows}) r).mp h
    exact ⟨s, ⟨rows, mem, allowed⟩, eq⟩
  · rintro ⟨s, ⟨rows, mem, allowed⟩, eq⟩
    exact ⟨rows, mem, (Query.mem_possibleResults_iff_meaningOn
      (context := {base with subqueries := independentInput b.index rows}) simple hb
      (listable {base with subqueries := independentInput b.index rows}) r).mpr ⟨s, allowed, eq⟩⟩

/-- A returned list contains exactly the canonical forms of the rankings permitted by
the root meaning. Apply the law for the first successful body listing. -/
theorem ExpressionRoot.mem_listings_iff {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat)
    {rs : List (Ranked (List Value))} (listed : p.listings base db initial fuel = some rs)
    (r : Ranked (List Value)) :
    r ∈ rs ↔ ∃ s, p.meaning base db initial s ∧ s.canon = r := by
  cases h : p.concatListings base db initial fuel with
  | none => exact p.mem_scalarListings_iff _ _ _ _ (by simpa [listings, h] using listed) _
  | some xs =>
    obtain rfl : xs = rs := by simpa [listings, h] using listed
    exact p.mem_concatListings_iff _ _ _ _ h _

/-- A successful listing contains a ranking, including when that ranking has no rows.
The final guard tests the deduplicated list before returning it. -/
theorem ExpressionRoot.listings_ne_nil {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat)
    {rs : List (Ranked (List Value))} (listed : p.listings base db initial fuel = some rs) :
    rs ≠ [] := by
  cases h : p.concatListings base db initial fuel with
  | none =>
    have ok : p.scalarListings base db initial fuel = some rs := by simpa [listings, h] using listed
    unfold scalarListings at ok
    split at ok <;> try contradiction
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i nonempty
    cases ok
    exact fun empty => nonempty (List.isEmpty_iff.mpr empty)
  | some xs =>
    obtain rfl : xs = rs := by simpa [listings, h] using listed
    unfold concatListings at h
    split at h <;> try contradiction
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    rename_i nonempty
    cases h
    exact fun empty => nonempty (List.isEmpty_iff.mpr empty)

end Belay.Sqlite.Model.Resolved
