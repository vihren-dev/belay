module

import all Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.BlockListable
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ConcatListingLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionBodyListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionCutListingLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionKeyProductLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionKeyReadsLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionReadSoundLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionScalarListingLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionSeedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTotalReadsLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.KeyedEntriesLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws

public section

set_option doc.verso true

/-! The rankings enumerated for an expression root. -/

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

/-- The product listing contains precisely the permitted canonical rankings. Extend each
assignment with the permitted sample at unobserved keys. Conversely restrict a permitted
lookup to the keys of the fixed scan. Agreement on these rows preserves its result. -/
private theorem ExpressionRoot.mem_keyListings {q : Query} (p : ExpressionRoot q)
    (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat) {rs}
    (listed : p.keyListings base db initial fuel = some rs) (r : Ranked (List Value)) :
    r ∈ rs ↔ ∃ s, p.meaning base db initial s ∧ s.canon = r := by
  unfold ExpressionRoot.keyListings at listed
  split at listed <;> try contradiction
  rename_i b one
  obtain ⟨_, gates, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨bound, hb, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨⟨n, width⟩, scan, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨_, _, listed⟩ := Option.bind_eq_some_iff.mp listed
  obtain ⟨j, hj, listed⟩ := Option.bind_eq_some_iff.mp listed
  cases j with
  | error => contradiction
  | ok src =>
    obtain ⟨fs, product, listed⟩ := Option.bind_eq_some_iff.mp listed
    cases listed
    simp [guard, failure, Bool.and_eq_true] at gates
    obtain ⟨_, fits, outer, simple, plain, dist, total⟩ := gates
    let lower := p.levels base db initial [] b.height
    have length_ : lower.length = b.height + 1 := p.levels_length ..
    let keys := (src.rows.map b.cells).eraseDups
    let sample := p.read [] db initial lower
    let default_ := fun (k : Option (List Value)) => (sample b.index (k.getD [])).rows
    let allowed := fun k rows => ∃ rank, b.meaning lower db initial k rank ∧ rank.arrange rows
    let ctx := fun f => {base with subqueries := f}
    let P := fun g => r ∈ bound.possibleResults (ctx (keyedInput b g)) src.rows
    have mem : b ∈ p.expansion.bodies := one ▸ List.mem_cons_self
    have hrow (row) : b.cells row ∈ keys ↔ ∃ s ∈ src.rows, b.cells s = b.cells row := by
      simp [keys]
    have live : ∀ k ∈ keys, ∃ row, k = b.cells row := by
      intro k hk
      obtain ⟨row, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hk)
      exact ⟨row, rfl⟩
    have safe := p.readsSucceed_of_total base db initial total [] (ExpressionTable.valid_nil ..)
    have sampleOk := p.permitted_reads base db initial [] b.height
      (ExpressionTable.valid_nil ..) safe
    have fallback (k) (dom : ∃ row, k = b.cells row) : allowed k (default_ k) := by
      obtain ⟨row, rfl⟩ := dom
      have h := (sampleOk.2 b mem ((b.cells row).getD [])).2
      have hi : b.height < lower.length := by omega
      change (if b.height ≥ lower.length then _ else _) at h
      rw [ite_eq_right (Nat.not_le_of_lt hi), b.cells_idem] at h
      obtain ⟨rank, rows, ok, arr, eq⟩ := h
      have same : default_ (b.cells row) = rows := congrArg SubqueryRun.rows eq
      exact ⟨rank, ok, same ▸ arr⟩
    have stable (f g) (eq : ∀ k ∈ keys, f k = g k) : P f → P g := by
      have ctxs (row) (hr : row ∈ src.rows) :
          (ctx (keyedInput b f)).AgreesAt (ctx (keyedInput b g)) row :=
        ⟨rfl,rfl,rfl,rfl,fun i => by simp [ctx, keyedInput, eq _ ((hrow row).mpr ⟨row, hr, rfl⟩)]⟩
      obtain ⟨l,o,e⟩ := Query.bindWindow_some _ _ _ hb
      unfold P
      rw [plainResults_agree bound _ _ _ ctxs (e ▸ simple) (e ▸ plain)]
      exact id
    have productLaw := on_keys_iff keys default_ _ allowed (fun k => ∃ row, k = b.cells row)
      live fallback (fun k _ vs found v => b.inputArrangements_iff _ _ _ _ _ length_ found v)
      _ product (nodup_eraseDups _) P stable
    have meaning (s) : p.meaning base db initial s ↔ ∃ g,
        (∀ row, allowed (b.cells row) (g (b.cells row))) ∧
        q.meaningOn (ctx (keyedInput b g)) (Bag.ofList src.rows) s := by
      rw [p.single_leaf_iff base db initial one fits total s
        (fun f => q.meaningOn (ctx f) (Bag.ofList src.rows) s) ?_]
      · constructor
        · rintro ⟨f, reads, ok⟩
          obtain ⟨g, hg, rfl⟩ := (keyed_reads p _ _ lower one (by omega) f).mp reads
          exact ⟨g, hg, ok⟩
        · rintro ⟨g, hg, ok⟩
          exact ⟨_, (keyed_reads p _ _ lower one (by omega) _).mpr ⟨g, hg, rfl⟩, ok⟩
      · intro f below
        rw [ExpressionRoot.tree, outer]
        have ⟨keep, same⟩ := scanJoin q base (ctx f) db initial scan
        exact Occurrences.leaf_meaning_iff _ _ _ _ _ simple keep (same.symm.trans hj) s
    have listable (c : EvalContext) : q.listableOn c src.rows = true := by
      simp [Query.listableOn, Query.headCertain, recordsCertain, recordsCertainOf, plain,
        Query.distinctRecordsCertain, dist]
    have results g := Query.mem_possibleResults_iff_meaningOn (context := ctx (keyedInput b g))
      simple hb (listable _) r
    simp only [List.mem_eraseDups, List.mem_flatMap, meaning]
    change (∃ f ∈ fs, P f) ↔ _
    rw [productLaw]
    constructor
    · rintro ⟨g, ok, h⟩
      obtain ⟨s, hs, eq⟩ := (results g).mp h
      exact ⟨s, ⟨g, fun row => ok _ ⟨row,rfl⟩, hs⟩, eq⟩
    · rintro ⟨s, ⟨g, ok, hs⟩, eq⟩
      exact ⟨g, fun k ⟨row, e⟩ => e ▸ ok row, (results g).mpr ⟨s,hs,eq⟩⟩

/-- A returned list contains exactly the canonical forms of the rankings permitted by
the root meaning. Apply the law for the first successful body listing. -/
theorem ExpressionRoot.mem_listings_iff {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat)
    {rs : List (Ranked (List Value))} (listed : p.listings base db initial fuel = some rs)
    (r : Ranked (List Value)) :
    r ∈ rs ↔ ∃ s, p.meaning base db initial s ∧ s.canon = r := by
  have first := Option.eq_some_of_filter_eq_some listed
  cases h : p.concatListings base db initial fuel with
  | none => exact p.mem_keyListings _ _ _ _ (by simpa [h] using first) _
  | some xs =>
    obtain rfl : xs = rs := by simpa [h] using first
    exact p.mem_concatListings_iff _ _ _ _ h _

/-- A successful listing contains a ranking, including when that ranking has no rows.
The final guard tests the deduplicated list before returning it. -/
theorem ExpressionRoot.listings_ne_nil {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (fuel : Nat)
    {rs : List (Ranked (List Value))} (listed : p.listings base db initial fuel = some rs) :
    rs ≠ [] := by
  have keep := (Option.filter_eq_some_iff.mp listed).2
  rintro rfl
  contradiction

end Belay.Sqlite.Model.Resolved
