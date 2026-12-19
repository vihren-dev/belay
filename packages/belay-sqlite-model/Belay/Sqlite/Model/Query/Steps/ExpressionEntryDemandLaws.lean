module

public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Steps.BlockDemandLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
import Belay.Sqlite.Model.Bags.CanonicalLaws
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.SourceLaws
import all Belay.Sqlite.Model.Query.Steps.BlockDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionReadLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.OccurrenceLaws

public section

set_option doc.verso true

/-! Record the finite set of expression entries needed to replay an input. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Normalizing the cells in a key a second time gives the same key. An independent
body always uses the absent key. A dependent body's prefix already has its required width. -/
theorem ExpressionBody.cells_idem (b : ExpressionBody) (row : List Value) :
    b.cells ((b.cells row).getD []) = b.cells row := by
  cases h : b.lowest with
  | none => simp [cells, h]
  | some n =>
    simp only [cells, h, Option.map_some, Option.getD_some, Option.some.injEq]
    generalize he : outerCells b.query.outer row = xs
    have len : xs.length = b.query.outer := he ▸ outerCells_length ..
    simp [outerCells, ← len]

/-- At every result, the first row in group order is a valid scalar pick. An empty
group contributes no canonical group. A nonempty group contributes a first group
which contains its first row. -/
theorem scalarPickValid_head {α : Type} [DecidableEq α] (gs : List (List α)) :
    scalarPickValid gs gs.flatten.head? := by
  induction gs with
  | nil => simp [scalarPickValid, Ranked.canon_nil]
  | cons g gs ih =>
    cases g with
    | nil =>
      simpa [scalarPickValid, Ranked.canon_cons_ofList, Ranked.allEqual_iff] using ih
    | cons x xs =>
      simp only [scalarPickValid, List.map_cons, Ranked.canon_cons_ofList, List.flatten_cons,
        List.cons_append, List.head?_cons]
      by_cases eq : Ranked.allEqual (x :: xs) = true <;> simp [eq, Bag.mem_ofList]

/-- For every reader and optional body result there is a valid pick that keeps the row
order. Use the existing head for a scalar and the unit choice for the other readers. -/
theorem ExpressionReader.exists_keep (k : ExpressionReader) (r : Option NestedResult) :
    ∃ pick : k.Pick, k.ValidPick pick r ∧
      expressionInput r (k.first? pick) = expressionInput r none := by
  cases k with
  | membership | existence => exact ⟨(), trivial, rfl⟩
  | scalar =>
    cases r with
    | none => exact ⟨none, trivial, rfl⟩
    | some res =>
      refine ⟨res.groups.flatten.head?, scalarPickValid_head _, ?_⟩
      simp only [expressionInput, first?]
      cases res.groups.flatten <;> simp [selectFirst]

/-- At this stack the entry has a normalized key and each available body run is valid.
Its pick is valid, including for a missing result. If the read succeeds, it equals the
specified input on the normalized key. A softened input needs no match. -/
def ExpressionEntry.Replays {q : Query} {p : ExpressionRoot q} (e : ExpressionEntry p)
    (ls : List EvalContext) (db : Database) (initial : Option Database)
    (f : Nat → List Value → SubqueryRun) : Prop :=
  let b := p.expansion.bodies[e.body]
  let r := b.run ls db initial e.cells e.inner
  let input := expressionInput r (b.reader.first? e.pick)
  e.cells = b.cells (e.cells.getD []) ∧ r.all (·.valid) = true ∧ b.reader.ValidPick e.pick r ∧
    (input.fault = .none → input = f b.index (e.cells.getD []))

-- Keep the descriptor bounds proof in the theorem type across the module boundary.
set_option backward.proofsInPublic true in
/-- A permitted body at the head of its height stack needs only finitely many lower
reads to choose an entry for its key. The entry is valid even if the body fails.
If the body succeeds its rows reproduce the permitted arrangement. Preserve the
selected clause derivation, realize its row order, then keep the actual first row. -/
theorem ExpressionRoot.demand_entry {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (n : Nat) (ls : List EvalContext)
    (length : ls.length = n + 1) (f : Nat → List Value → SubqueryRun)
    (reads : p.PermittedReads db initial ls f) (j : Fin p.expansion.bodies.length)
    (height : p.expansion.bodies[j].height = n) (row : List Value) :
    FiniteDemand (fun key (t : ExpressionTable p) =>
      StackAgreesAt base ls (p.levels base db initial t n) key) fun t =>
      ∃ e : ExpressionEntry p, e.body = j ∧ e.cells = p.expansion.bodies[j].cells row ∧
        e.Replays (p.levels base db initial t n) db initial f := by
  let b := (p.expansion.bodies[j]'j.isLt)
  change b.height = n at height
  have fit : b.height < ls.length := by omega
  obtain ⟨coherent, choice⟩ := reads.2 b (List.getElem_mem ..) row
  simp only [Nat.not_le_of_lt fit, ↓reduceIte] at choice
  obtain ⟨rank, rows, permitted, arranged, value⟩ := choice
  cases shape : ls with
  | nil => simp [shape] at fit
  | cons ctx rest =>
    have exactDepth : ls.length - (b.height + 1) = 0 := by omega
    unfold ExpressionBody.meaning at permitted
    rw [exactDepth, List.drop_zero, shape] at permitted
    have head := Occurrences.demand_head (q := b.query) (cs := b.children) base db initial
      (some ((b.cells row).getD [])) ls
      id (fun _ _ _ h => h) (rank := rank) (by rw [shape]; exact permitted.2)
    obtain ⟨keys, works⟩ := head
    refine ⟨keys, fun t same => ?_⟩
    let stack := p.levels base db initial t n
    have len : stack.length = n + 1 := p.levels_length ..
    have sel := works stack (len.trans length.symm) (by rwa [shape])
    obtain ⟨cert, good⟩ := Occurrences.complete_arrangement _ db initial _ _ sel arranged
    let run := b.run stack db initial (b.cells row) cert
    have ran : run = (b.tree.run (stack.headD base) db initial cert
        (some ((b.cells row).getD [])) (some stack.tail)).head?.join := by
      unfold run ExpressionBody.run
      simp only [guard, ↓reduceIte, len, height, Nat.le_refl, Nat.sub_self, List.drop_zero,
        bind, pure, Pure.pure, Option.bind]
      cases he : stack with
      | nil => simp [he] at len
      | cons => rfl
    obtain ⟨pick, ok, untouched⟩ := b.reader.exists_keep run
    refine ⟨⟨j, b.cells row, cert, pick⟩, rfl, rfl, b.cells_idem row |>.symm, ?_, ok, ?_⟩
    · change run.all (·.valid) = true
      rw [Option.all_eq_true, ran]
      exact fun r hr => (good r hr).1
    · change (expressionInput run _).fault = .none → expressionInput run _ = _
      rw [untouched, ← coherent _ (b.cells_idem row).symm, value]
      intro clean
      cases hr : run with
      | none => simp [hr, expressionInput] at clean
      | some r =>
        rw [hr] at clean
        have flags : r.hasRanking = true ∧ r.ending = .done := by
          simpa [expressionInput, Bool.and_eq_true] using clean
        have out := (good r (ran.symm.trans hr)).2 flags.1
        simp [expressionInput, selectFirst, out, flags.1, flags.2]

/-! Checking an expression certificate establishes that the query result is permitted. -/

/-- Every stack built from a valid table whose reads all succeed is permitted at its depth.
Induct on depth, using {name}`ExpressionRoot.permitted_reads` at each successor.
{name}`ExpressionRoot.read_depth_eq` preserves each answer available at the preceding depth. -/
theorem ExpressionRoot.permitted_levels {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n : Nat)
    (valid : t.Valid base db initial) (safe : p.ReadsSucceed base db initial t) :
    p.PermittedLevels base db initial n (p.levels base db initial t n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine ⟨_, _, ih, p.permitted_reads base db initial t n valid safe, ?_, rfl⟩
    intro b mem fits row
    cases n with
    | zero => omega
    | succ n =>
      apply p.read_depth_eq
      intro a ha same
      rw [p.body_eq ha mem same]
      omega

/-- For every valid certificate whose expression reads all succeed, if its root run supplies
a ranking, the root meaning permits that ranking. Apply {name}`Occurrences.permits_head`
in the original context or in the permitted stack of the table. -/
theorem ExpressionRoot.sound {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (c : p.Cert) {r : NestedResult}
    (valid : p.Valid base db initial c) (safe : p.ReadsSucceed base db initial c.2)
    (ran : p.run base db initial c = some r) (ranked : r.hasRanking = true) :
    p.meaning base db initial r.ranked := by
  have good := valid.2
  rw [ran] at good
  unfold run at ran
  unfold meaning
  split at ran
  · rename_i plain
    simp only [plain, ↓reduceIte]
    exact Occurrences.permits_head base db initial c.1 none none ran good ranked
  · rename_i table
    simp only [table]
    exact ⟨_, p.permitted_levels base db initial c.2 _ valid.1 safe,
      Occurrences.permits_head _ db initial c.1 none _ ran good ranked⟩

/-- For any root whose default expression reads all succeed, if the sample run gives a
ranking, its rows arrange a permitted ranking. The sample is valid at every depth. Apply
{name}`ExpressionRoot.sound` and arrange the rows in group order. -/
theorem ExpressionRoot.sample_sound {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) {r : NestedResult}
    (safe : p.ReadsSucceed base db initial [])
    (ran : p.run base db initial p.sample = some r) (ranked : r.hasRanking = true) :
    ∃ rank, p.meaning base db initial rank ∧ rank.arrange r.groups.flatten :=
  ⟨_, p.sound base db initial p.sample (p.valid_sample ..) safe ran ranked,
    Ranked.arrange_map_ofList _⟩

/-- For every certificate and requested ranking, if the Level 1 check passes and all its
expression reads succeed, the meaning permits a ranking with the requested canonical form.
Extract the checked run and apply {name}`ExpressionRoot.sound`. -/
theorem ExpressionRoot.check_sound {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (c : p.Cert) (wanted : Ranked (List Value))
    (checked : p.check base db initial c wanted = true)
    (safe : p.ReadsSucceed base db initial c.2) :
    ∃ rank, p.meaning base db initial rank ∧ rank.canon = wanted.canon := by
  obtain ⟨valid, r, ran, ranked, _, canon⟩ := (p.check_iff ..).mp checked
  exact ⟨_, p.sound base db initial c valid safe ran ranked, canon⟩

end Belay.Sqlite.Model.Resolved
