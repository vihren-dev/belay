module

public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.BlockDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionScalarLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableShapeLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! Realize a permitted stack of expression contexts by a table of entries. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

-- Keep the descriptor bounds proof in the theorem type across the module boundary.
set_option backward.proofsInPublic true in
/-- For any finite list of rows, a valid finite table reproduces a permitted stack on
those rows. Its entries lie strictly below the stack depth. Assume reads in valid
tables succeed. At each height collect the lower demands, realize them first, and add
one replay entry for each requested normalized key. -/
theorem ExpressionRoot.realize_levels {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database)
    (safe : ∀ t : ExpressionTable p, t.Valid base db initial → p.ReadsSucceed base db initial t)
    (n : Nat) (ls : List EvalContext) (allowed : p.PermittedLevels base db initial n ls)
    (rows : List (List Value)) :
    ∃ t : ExpressionTable p, t.Valid base db initial ∧
      (∀ e ∈ t, p.expansion.bodies[e.body].height < n) ∧
      ∀ row ∈ rows, StackAgreesAt base ls (p.levels base db initial t n) row := by
  induction n generalizing ls rows with
  | zero =>
    refine ⟨[], ExpressionTable.valid_nil .., by simp, ?_⟩
    rw [show ls = [_] from allowed]
    exact fun row _ j => EvalContext.agreesAt_self _ row
  | succ n ih =>
    obtain ⟨lower, f, permitted, reads, coherent, rfl⟩ := allowed
    let indices := (List.finRange p.expansion.bodies.length).filter fun j =>
      (p.expansion.bodies.get j).height == n
    let jobs := indices.flatMap fun j => rows.map fun row => (j, row)
    let key := fun (job : Fin p.expansion.bodies.length × List Value) =>
      let b := p.expansion.bodies.get job.1
      (b.index, b.cells job.2)
    let suitable (t : ExpressionTable p) (e : ExpressionEntry p) :=
      (p.expansion.bodies.get e.body).height = n ∧ e.Replays (p.levels base db initial t n) db initial f
    have demands := FiniteDemand.all (agree := fun row t =>
      StackAgreesAt base lower (p.levels base db initial t n) row) jobs
      (P := fun job t => ∃ e, e.key = key job ∧ suitable t e) (by
        intro job hj
        obtain ⟨j, mem, chosen⟩ := List.mem_flatMap.mp hj
        obtain ⟨row, _, rfl⟩ := List.mem_map.mp chosen
        have hn := beq_iff_eq.mp (List.mem_filter.mp mem).2
        apply (p.demand_entry base db initial n lower (permitted_length permitted) f reads
          j hn row).imp
        intro t h
        obtain ⟨e, ej, cells, ok⟩ := h
        subst j
        exact ⟨e, Prod.ext rfl cells, hn, ok⟩)
    obtain ⟨extra, entries⟩ := demands
    obtain ⟨t, valid, low, old⟩ := ih lower permitted (rows ++ extra)
    have supply := entries t fun row hr => old row (List.mem_append_right _ hr)
    obtain ⟨es, distinct, layer, cover⟩ := witnesses_for_keys (jobs.map key) ExpressionEntry.key
      (suitable t) (by
        intro k hk
        obtain ⟨job, hj, rfl⟩ := List.mem_map.mp hk
        exact supply job hj)
    let u : ExpressionTable p := es ++ t
    obtain ⟨vu, stacks⟩ := p.extend_height base db initial t es n f valid low distinct layer
    have stack := stacks n (Nat.le_refl _)
    refine ⟨u, vu, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_le (Nat.le_of_eq (layer e he).1)
      · exact Nat.lt_succ_of_lt (low e he)
    · intro row member
      have agrees := old row (List.mem_append_left _ member)
      rw [← stack] at agrees
      intro pos
      cases pos with
      | succ j => exact agrees j
      | zero =>
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        apply p.agree_reads base db initial n lower (p.levels base db initial u n) f
          (p.read u db initial (p.levels base db initial u n)) row
          ⟨lower, f, permitted, reads, coherent, rfl⟩
          (p.permitted_levels base db initial u (n+1) vu (safe u vu)) agrees
        intro b mem height
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
        let i : Fin p.expansion.bodies.length := ⟨j, hj⟩
        have job : (i, row) ∈ jobs := List.mem_flatMap.mpr ⟨i,
          List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr height⟩,
          List.mem_map.mpr ⟨row, member, rfl⟩⟩
        apply Eq.symm
        apply p.read_covered db initial _ es t f _ (List.getElem_mem hj) row
          (cover _ (List.mem_map.mpr ⟨(i,row),job,rfl⟩))
          (fun e he => stack.symm ▸ (layer e he).2) (reads.2 _ (List.getElem_mem hj) row).1
        exact height ▸ safe u vu _ (List.getElem_mem hj) row

/-! Characterize the joint choices for a finite set of expression keys. -/

/-- On distinct keys, a successful product contains exactly the assignments that select a
listed value at each key and the fallback elsewhere. Induct on the keys. Removing the first
override recovers an assignment for the tail. -/
theorem mem_choicesAt {κ α : Type} [DecidableEq κ] (fallback : κ → α)
    (options : κ → Option (List α)) (keys : List κ) (fuel : Nat)
    {fs : List (κ → α)} (listed : choicesAt fallback options keys fuel = some fs)
    (unique : keys.Nodup) (f : κ → α) :
    f ∈ fs ↔ (∀ k ∈ keys, ∃ vs, options k = some vs ∧ f k ∈ vs) ∧
        ∀ k ∉ keys, f k = fallback k := by
  induction keys generalizing fs fuel f with
  | nil =>
    simp only [choicesAt] at listed
    split at listed <;> cases listed
    simp [funext_iff]
  | cons k ks ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    unfold choicesAt at listed
    obtain ⟨vs, hv, listed⟩ := Option.bind_eq_some_iff.mp listed
    obtain ⟨_, _, listed⟩ := Option.bind_eq_some_iff.mp listed
    obtain ⟨rest, hr, eq⟩ := Option.bind_eq_some_iff.mp listed
    cases eq
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨v, h, mem⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
      obtain ⟨allowed, default_⟩ := (ih _ hr unique _).mp hg
      constructor
      · intro key member
        rcases List.mem_cons.mp member with rfl | inside
        · exact ⟨vs, hv, by simpa using h⟩
        · have ne : key ≠ k := fun eq => fresh (eq ▸ inside)
          simpa [ne] using allowed key inside
      · intro key missing
        simp only [List.mem_cons, not_or] at missing
        simp [missing.1, default_ key missing.2]
    · rintro ⟨allowed, default_⟩
      let g := fun key => if key = k then fallback k else f key
      have chosen := allowed k List.mem_cons_self
      simp only [hv, Option.some.injEq, exists_eq_left'] at chosen
      refine ⟨f k, chosen, List.mem_map.mpr ⟨g, (ih _ hr unique g).mpr ⟨?_, ?_⟩, ?_⟩⟩
      · intro key inside
        have ne : key ≠ k := fun eq => fresh (eq ▸ inside)
        simpa [g,ne] using allowed key (List.mem_cons_of_mem _ inside)
      · intro key miss
        by_cases eq : key = k
        · simp [g, eq]
        · simpa [g, eq] using default_ key (by simp [eq, miss])
      · funext key
        by_cases eq : key = k <;> simp [eq, g]

/-- Suppose the product succeeds on distinct keys in the domain. At each key, every
successful option list contains exactly the allowed values. The fallback is allowed
throughout the domain. Suppose agreement on these keys preserves a property. Then some
listed assignment has that property exactly when some assignment allowed throughout the
domain has it. Keep the choices on the observed keys and extend the rest with the fallback. -/
theorem on_keys_iff {κ α : Type} [DecidableEq κ] (keys : List κ)
    (fallback : κ → α) (options : κ → Option (List α)) (allowed : κ → α → Prop)
    (domain : κ → Prop) (ready : ∀ k ∈ keys, domain k)
    (default_ : ∀ k, domain k → allowed k (fallback k))
    (exact_ : ∀ k ∈ keys, ∀ vs, options k = some vs → ∀ v, v ∈ vs ↔ allowed k v)
    (fuel : Nat) {fs : List (κ → α)} (listed : choicesAt fallback options keys fuel = some fs)
    (unique : keys.Nodup) (P : (κ → α) → Prop)
    (stable : ∀ f g, (∀ k ∈ keys, f k = g k) → P f → P g) :
    (∃ f ∈ fs, P f) ↔ ∃ g, (∀ k, domain k → allowed k (g k)) ∧ P g := by
  have available : ∀ k ∈ keys, ∃ vs, options k = some vs := by
    clear P stable exact_ ready default_ unique
    induction keys generalizing fs fuel with
    | nil => simp
    | cons k ks ih =>
      unfold choicesAt at listed
      obtain ⟨vs, hv, listed⟩ := Option.bind_eq_some_iff.mp listed
      obtain ⟨_, _, listed⟩ := Option.bind_eq_some_iff.mp listed
      obtain ⟨_, hr, _⟩ := Option.bind_eq_some_iff.mp listed
      intro key hk
      rcases List.mem_cons.mp hk with rfl | inside
      · exact ⟨vs, hv⟩
      · exact ih _ hr _ inside
  constructor
  · rintro ⟨f, member, h⟩
    obtain ⟨ok, off⟩ := (mem_choicesAt _ _ _ _ listed unique f).mp member
    refine ⟨f, fun k dom => ?_, h⟩
    by_cases hk : k ∈ keys
    · obtain ⟨vs, hv, member⟩ := ok k hk
      exact (exact_ k hk vs hv _).mp member
    · rw [off k hk]
      exact default_ k dom
  · rintro ⟨g, ok, h⟩
    let f := fun k => if k ∈ keys then g k else fallback k
    refine ⟨f, (mem_choicesAt _ _ _ _ listed unique f).mpr ⟨?_, ?_⟩, ?_⟩
    · intro k hk
      obtain ⟨vs, hv⟩ := available k hk
      exact ⟨vs, hv, (exact_ k hk vs hv _).mpr (by simpa [f,hk] using ok k (ready k hk))⟩
    · intro k hk
      simp [f,hk]
    · exact stable g f (fun k hk => by simp [f,hk]) h

/-! Agreement on the listed keys preserves expression reads and scan results. -/

/-- With one descriptor at an available depth, a permitted lookup chooses one body
arrangement per normalized key and returns empty rows for every other index. Every such
assignment gives a permitted lookup. Recover
the assignment by reading the normalized cells and apply the sharing condition. -/
theorem keyed_reads {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) (lower : List EvalContext) {b : ExpressionBody}
    (one : p.expansion.bodies = [b]) (height : b.height < lower.length)
    (f : Nat → List Value → SubqueryRun) :
    p.PermittedReads db initial lower f ↔ ∃ g,
      (∀ row, ∃ rank, b.meaning lower db initial (b.cells row) rank ∧
        rank.arrange (g (b.cells row))) ∧ f = keyedInput b g := by
  have mem : b ∈ p.expansion.bodies := one ▸ List.mem_cons_self
  constructor
  · intro h
    let g := fun (k : Option (List Value)) => (f b.index (k.getD [])).rows
    have value (row) : f b.index row = {rows := g (b.cells row), fault := .none} := by
      have ⟨same, allowed⟩ := h.2 b mem row
      simp only [Nat.not_le_of_lt height, ↓reduceIte] at allowed
      obtain ⟨_, rows, _, _, eq⟩ := allowed
      have copy := same ((b.cells row).getD []) (b.cells_idem row).symm
      change f b.index row = { rows := (f b.index ((b.cells row).getD [])).rows, fault := .none }
      rw [← copy, eq]
    refine ⟨g, ?_, ?_⟩
    · intro row
      have allowed := (h.2 b mem row).2
      simp only [Nat.not_le_of_lt height, ↓reduceIte] at allowed
      obtain ⟨r, rows, ok, arr, eq⟩ := allowed
      have same : g (b.cells row) = rows := congrArg SubqueryRun.rows ((value row).symm.trans eq)
      exact ⟨r, ok, same ▸ arr⟩
    · funext i row
      by_cases eq : i = b.index
      · simpa [keyedInput,eq] using value row
      · rw [h.1 i (by simpa [one] using Ne.symm eq)]
        simp [keyedInput, eq]
  · rintro ⟨g, ok, rfl⟩
    constructor
    · intro i absent row
      simp [keyedInput, Ne.symm (absent b mem)]
    · intro b' hb row
      obtain rfl := List.mem_singleton.mp (one ▸ hb)
      refine ⟨fun _ h => by simp [keyedInput,h], ?_⟩
      simp only [Nat.not_le_of_lt height, ↓reduceIte]
      obtain ⟨r, hr, arr⟩ := ok row
      exact ⟨r, _, hr, arr, by simp [keyedInput]⟩

/-- For a plain noncompound block, agreement on each source row preserves the listed
rankings. Compare the filter and the records on the rows it keeps. -/
theorem plainResults_agree (q : Query) (a b : EvalContext) (rows : List (List Value))
    (ok : ∀ row ∈ rows, a.AgreesAt b row) (simple : q.compound = none)
    (plain : q.aggregate = false) :
    q.possibleResults a rows = q.possibleResults b rows := by
  have keep : filtered a q rows = filtered b q rows := by
    apply List.filter_congr
    intro row hr
    cases q.filter <;> simp [((ok row hr).eval _).1]
  have same : records a q (filtered a q rows) = records b q (filtered b q rows) := by
    rw [← keep]
    simp only [records, plain, Bool.false_eq_true, ↓reduceIte]
    apply List.map_congr_left
    intro row h
    have here := ok row (List.mem_filter.mp h).1
    have calls (call : Aggregate) : call.eval a [row] = call.eval b [row] :=
      call.eval_agrees _ _ (by simpa using here)
    simp only [calls, fun e => (here.eval e).1]
  simp only [Query.possibleResults, Query.tieGroupRows, Query.uniqueRecords, simple, same]

/-- A successful scan size check fixes the joined source independently of the context.
No derived source is skipped. Inspect the seed and the two table origins. -/
theorem scanJoin (q : Query) (a b : EvalContext) (db : Database) (initial : Option Database)
    {size} (ok : q.scanSize db initial = some size) :
    q.skipsDerived b = false ∧
    q.joinOccurrences a db initial q.sources [] ⟨[[]],0,.none,[]⟩ =
      q.joinOccurrences b db initial q.sources [] ⟨[[]],0,.none,[]⟩ := by
  unfold Query.scanSize at ok
  split at ok <;> try contradiction
  all_goals rename_i hs
  all_goals constructor
  all_goals first | solve | simp [Query.skipsDerived, hs, Source.isSubquery] | rw [hs]; rfl

end Belay.Sqlite.Model.Resolved
