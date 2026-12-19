module

public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.ConcatListingLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLevelRealizationLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionReadLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionScalarLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStructureLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.GroupLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedListingLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! Relate choices at a window cut to the possible lists of input rows. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- When the stack length is the body height plus one and the window lister succeeds,
a row list occurs exactly when it arranges a ranking permitted at the supplied key.
The fixed child rankings determine the source bag. The block listing law then gives
the possible tie orders, and the window selects a slice of each order. -/
theorem ExpressionBody.cutInputs_iff (b : ExpressionBody) (lower : List EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value)) (fuel : Nat)
    (depth : lower.length = b.height + 1) {inputs : List (List (List Value))}
    (listed : b.cutInputs lower db initial key fuel = some inputs) (rows : List (List Value)) :
    rows ∈ inputs ↔ ∃ rank, b.meaning lower db initial key rank ∧ rank.arrange rows := by
  cases lower with
  | nil => contradiction
  | cons ctx tail =>
    simp only [cutInputs] at listed
    obtain ⟨_, shape, listed⟩ := Option.bind_eq_some_iff.mp listed
    obtain ⟨ranks, fixed, listed⟩ := Option.bind_eq_some_iff.mp listed
    obtain ⟨_, equal, listed⟩ := Option.bind_eq_some_iff.mp listed
    obtain ⟨j, hj, listed⟩ := Option.bind_eq_some_iff.mp listed
    cases j with
    | error => contradiction
    | ok src =>
      obtain ⟨bound, hb, listed⟩ := Option.bind_eq_some_iff.mp listed
      obtain ⟨_, listable, listed⟩ := Option.bind_eq_some_iff.mp listed
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp listed
      cases eq
      simp [guard, failure, Bool.and_eq_true] at shape equal listable
      obtain ⟨simple, read⟩ := shape
      let cells := outerCells b.query.outer (key.getD [])
      let seed : SourceRows := ⟨[cells],cells.length,.none,cells⟩
      let ms := match tail with
        | [] => b.children.queries.map fun _ => (pure [] : ND (Ranked (List Value)))
        | next :: rest => b.children.meanings next db initial (some cells) (some rest)
      have chosen : (ms.mapM id : ND _) = pure ranks := by
        cases tail with
        | cons next rest => exact b.children.meanings_of_onlyRankings _ _ _ _ fixed
        | nil =>
          change some _ = some ranks at fixed
          cases fixed
          change ((b.children.queries.map fun _ => pure []).mapM id : ND _) = _
          induction b.children.queries <;> simp [*,List.mapM_cons]
      have join : joinMeanings ctx db initial b.query.sources ranks seed.toBag = pure src.toBag :=
        ND.ext (b.query.joinMeanings_iff ctx db initial _ _ ranks seed src equal hj)
      have block : b.query.blockOccurrenceMeaning ctx db initial seed.toBag ms =
          b.query.meaningOn ctx (Bag.ofList src.rows) := by
        simp only [Query.blockOccurrenceMeaning, read, Bool.false_eq_true, ↓reduceIte,
          chosen, pure_bind, join]
        rfl
      have body (r) : b.meaning (ctx :: tail) db initial key r ↔
          b.query.meaningOn ctx (Bag.ofList src.rows) r := by
        simp only [ExpressionBody.meaning, depth, Nat.sub_self, List.drop_zero, Nat.lt_succ_self,
          true_and, Occurrences.meanings, simple, List.mem_singleton, exists_eq_left]
        cases tail <;> exact Iff.of_eq (congrFun block r)
      have literal : bound.limitParameter = none := by
        obtain ⟨_, _, rfl⟩ := Query.bindWindow_some _ _ _ hb; rfl
      have certain := Query.blockMeaning_of_listable (Query.bound_simple hb simple) literal
        ((Query.listableOn_bound hb src.rows).trans listable)
      simp only [body, Query.meaningOn, hb, Option.some.injEq, exists_eq_left', certain,
        List.mem_eraseDups, List.mem_map, mem_groupOrders]
      rw [← ND.bind_apply, Ranked.window_arrange]
      simp [ND.map_apply, eq_comm]

/-- When the stack length is the body height plus one, every successful arrangement
listing gives exactly the arrangements of rankings permitted at the key. Apply the law
of the first successful test. -/
theorem ExpressionBody.inputArrangements_iff (b : ExpressionBody) (lower : List EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value)) (fuel : Nat)
    (depth : lower.length = b.height + 1) {inputs : List (List (List Value))}
    (listed : b.inputArrangements lower db initial key fuel = some inputs) (rows) :
    rows ∈ inputs ↔ ∃ rank, b.meaning lower db initial key rank ∧ rank.arrange rows := by
  cases h : b.fixedInputs lower db initial key fuel with
  | none => exact b.cutInputs_iff _ _ _ _ _ depth (by simpa [inputArrangements,h] using listed) _
  | some xs =>
    obtain rfl : xs = inputs := by simpa [inputArrangements,h] using listed
    exact b.fixedInputs_iff _ _ _ _ _ depth h _

/-! The rankings enumerated for an expression root. -/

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
