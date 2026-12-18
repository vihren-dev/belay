module

public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionReadLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedReadinessLaws

public section

set_option doc.verso true

/-! Existence of checked structural runs for expression bodies. -/

namespace Belay.Sqlite.Model.Resolved

/-- A safe block with a bound window and no sources succeeds on any faultless seed.
The safety law fixes the ending for each valid group arrangement. -/
private theorem seed_done (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (c : BlockCertificate) (seed : SourceRows) (quiet : seed.fault = .none)
    (simple : q.compound = none) (empty : q.sources = [])
    (bound : q.bindWindow ctx.parameters = some q) (safe : q.safeOnAnyRows) :
    RunEnd.done.Guarantees (q.runBlockOccurrences ctx db initial seed c fun _ => []) := by
  simp only [Query.runBlockOccurrences, Query.skipsDerived, empty, List.any_nil, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, bound, Option.isNone_some, Query.joinOccurrences,
    bind, Option.bind, pure, Pure.pure, RunEnd.Guarantees, Option.some.injEq, exists_eq_left',
    List.all_nil, Bool.true_and, Option.isSome_some]
  intro valid
  exact ⟨q.blockEnding_of_safe ctx q seed c simple bound safe quiet
    (BlockCertificate.arrangesGroups_of_valid ((BlockCertificate.valid_iff ..).mp valid)), by simp⟩

/-- If {name}`Occurrences.totalStructure` passes, each result of the forest run exists.
On a valid result the ending is successful and the ranking is present. This holds for
every context, database pair, certificate, enclosing row and optional context stack.
Induct over the forest. A child at exhausted depth supplies a successful empty result.
Apply the single-source and compound ending laws to the child guarantees. -/
theorem Occurrences.totalStructure_guarantees (ctx : EvalContext) (db : Database)
    (initial : Option Database) (t : Occurrences) (c : t.Cert) (outer : Option (List Value))
    (below : Option (List EvalContext)) (ok : t.totalStructure) :
    ∀ o ∈ t.run ctx db initial c outer below, RunEnd.done.Guarantees o := by
  induction t generalizing ctx outer below with
  | nil => simp [run]
  | cons q cs ss children siblings =>
    simp only [totalStructure, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨⟨lim, off⟩, shape⟩, sub⟩, rest⟩ := ok
    have binds := Query.bindWindow_literal ctx.parameters q lim off
    let cells := outer.elim [] (outerCells q.outer)
    let inputs := match below with
      | none => cs.run ctx db initial c.2.1 (some cells)
      | some [] => cs.queries.map fun _ => some ({} : NestedResult)
      | some (next :: tail) => cs.run next db initial c.2.1 (some cells) (some tail)
    have count : inputs.length = cs.queries.length := by
      cases below with
      | none => exact run_length ..
      | some ls => cases ls <;> simp [inputs, run_length, *]
    have done_ : ∀ o ∈ inputs, RunEnd.done.Guarantees o := by
      cases below with
      | none => exact children _ _ _ _ sub
      | some ls =>
        cases ls with
        | nil => simp [inputs, RunEnd.Guarantees]
        | cons => exact children _ _ _ _ sub
    intro o member
    rcases List.mem_cons.mp member with rfl | later
    · simp only [run] at *
      split
      · rename_i simple
        simp only [simple, Bool.and_eq_true, Bool.not_eq_true'] at shape
        obtain ⟨⟨⟨safe, plain⟩, deciding⟩, sources⟩ := shape
        have flag (seed : SourceRows) (uses) :
            q.runBlockOccurrences ctx db initial seed c.1.1 uses below.isSome =
              q.runBlockOccurrences ctx db initial seed c.1.1 uses := by
          cases below <;> first | rfl | exact q.runBlockOccurrences_of_plain plain deciding ..
        rw [flag]
        change RunEnd.done.Guarantees (q.runBlockOccurrences ctx db initial _ c.1.1
          fun _ => cs.queries.zip inputs)
        split at sources
        · rename_i empty kids
          simp only [kids, List.zip_nil_left]
          exact seed_done ctx db initial q _ _ rfl simple empty binds safe
        · rename_i kind i width cond child from_ kids
          cases ins : inputs with
          | nil => simp [kids, ins] at count
          | cons first tail =>
            have len := count
            simp [ins, kids] at len
            subst tail
            simp only [kids, List.zip_cons_cons, List.zip_nil_left]
            cases skip : q.skipsDerived ctx with
            | true => simp [Query.runBlockOccurrences, skip, RunEnd.Guarantees]
            | false =>
              apply q.singleSource_guarantees ctx db initial child _ _ from_ simple rfl skip
                (by simp [binds]) (done_ first (by simp [ins]))
              simp [Query.singleSourceEnding, binds, safe]
        · contradiction
      · rename_i cmp compound
        simp only [compound, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at shape
        change RunEnd.done.Guarantees (cmp.runOccurrences ctx q cells inputs _ _ below.isSome)
        have flag (block choices) : cmp.runOccurrences ctx q cells inputs block choices
            below.isSome = cmp.runOccurrences ctx q cells inputs block choices := by
          cases below with
          | none => rfl
          | some => exact cmp.runOccurrences_of_plain _ _ _ _ _ _ (by simp [shape.1])
        rw [flag]
        exact cmp.guarantees_done _ _ _ _ _ _ (count.trans shape.2) (by simp [binds]) done_
    · exact siblings _ _ _ _ rest _ later

/-! Success of expression reads under the readiness assumptions. -/

/-- At its checked height, each body runs in the head context with the remaining stack
and its supplied cells. The length law discharges the guard and gives a nonempty stack. -/
private theorem run_height {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (b : ExpressionBody)
    (cells : Option (List Value)) (c : b.tree.Cert) :
    let ls := p.levels base db initial t b.height
    b.run ls db initial cells c =
      (b.tree.run (ls.headD base) db initial c
        (some (cells.getD [])) (some ls.tail)).head?.join := by
  dsimp only
  unfold ExpressionBody.run
  simp only [p.levels_length, Nat.le_refl, guard, ↓reduceIte, Nat.sub_self, List.drop_zero,
    pure, Pure.pure, bind, Option.bind]
  cases h : p.levels base db initial t b.height with
  | nil => have := p.levels_length base db initial t b.height; simp [h] at this
  | cons => rfl

/-- If an independent leaf passes its fixed-cell ending test, its run exists for every
certificate and row at that context. Each valid result ends successfully with a ranking.
Apply the structural ending law and remove the vacuous softened-read guard. -/
private theorem fixed_guarantees (ctx : EvalContext) (db : Database) (initial : Option Database)
    (b : ExpressionBody) (c : b.tree.Cert) (leaf : b.children = .nil)
    (fixed : b.fixedLeaf ctx db initial = true) (row : List Value) (rest : List EvalContext) :
    RunEnd.done.Guarantees
      ((b.tree.run ctx db initial c (some ((b.cells row).getD [])) (some rest)).head?.join) := by
  simp only [ExpressionBody.fixedLeaf, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at fixed
  obtain ⟨⟨⟨⟨⟨_, independent⟩, simple⟩, plain⟩, deciding⟩, ending⟩ := fixed
  have g := b.tree.ending_guarantees ctx db initial (some []) 0 (e := .done)
    (by simpa only [List.head?_eq_getElem?] using ending) (by intro h; cases h) c
  cases b with
  | mk i reader query children lowest height =>
    change children = .nil at leaf
    subst children
    change query.compound = none at simple
    change lowest = none at independent
    change query.withoutExpressionSubqueries = true at plain
    change query.decidingReads = false at deciding
    cases query
    cases simple
    simp only [Occurrences.run, ExpressionBody.cells, independent,
      Option.map_none, Option.getD_none, List.head?_cons, Option.join_some,
      List.getElem?_cons_zero, Occurrences.queries, List.zip_nil_left, Option.isSome_some,
      Option.isSome_none, Query.runBlockOccurrences_of_plain plain deciding] at g ⊢
    exact g

/-- Suppose the total-read test passes. For any descriptor in the root, assume each lower
body read succeeds at its height on every row. Then every certificate for the descriptor
runs at its height on every row. Every valid result ends successfully with a ranking.
Apply the structural guarantee to a literal union. For a leaf, use the fixed-cell law
or the arbitrary-row rule with the height law for each earlier read. -/
private theorem body_guarantees {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (b : ExpressionBody)
    (mem : b ∈ p.expansion.bodies) (row : List Value) (c : b.tree.Cert)
    (earlier : ∀ a ∈ p.expansion.bodies, a.height < b.height → ∀ other,
      (p.read t db initial (p.levels base db initial t a.height) a.index other).fault = .none)
    (total : p.totalReads base db initial = true) :
    RunEnd.done.Guarantees (b.run (p.levels base db initial t b.height) db initial
      (b.cells row) c) := by
  rw [run_height]
  have ok := List.all_eq_true.mp total b mem
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at ok
  rcases ok with ok | ⟨_, structural⟩
  case inr =>
    let ls := p.levels base db initial t b.height
    apply b.tree.totalStructure_guarantees (ls.headD base) db initial c
      (some ((b.cells row).getD [])) (some ls.tail) structural
    exact List.mem_cons_self ..
  obtain ⟨leaf, fixed | totalLeaf⟩ := ok
  · have zero := fixed
    simp only [ExpressionBody.fixedLeaf, Bool.and_eq_true, beq_iff_eq] at zero
    rw [zero.1.1.1.1.1]
    exact fixed_guarantees _ db initial b c leaf fixed row _
  · let ctx := (p.levels base db initial t b.height).headD base
    have params : ctx.parameters = base.parameters := by
      cases h : b.height <;> simp [ctx, h, ExpressionRoot.levels, subqueryContext]
    have certain : ctx.Certain := by
      rw [EvalContext.certain_iff]
      exact (EvalContext.certain_iff (p.withTable base db initial t b.height)).mp
        (p.withTable_certain base db initial t b.height)
    have safe (i : Nat) (ok : p.lowerIndex b.height i = true) (row : List Value) :
        (ctx.subqueries i row).fault = .none := by
      cases height : b.height with
      | zero => simp [ctx, height, ExpressionRoot.levels, subqueryContext, EvalContext.plain_subqueries]
      | succ n =>
        change ((p.levels base db initial t b.height).headD base |>.subqueries i row).fault = .none
        rw [height]
        change (p.read t db initial (p.levels base db initial t n) i row).fault = .none
        by_cases hit : ∃ a ∈ p.expansion.bodies, a.index = i
        · obtain ⟨a, ha, rfl⟩ := hit
          have low : a.height < b.height := by simpa using List.all_eq_true.mp ok a ha
          rw [p.read_depth_eq base db initial t n a.height a.index row (fun d hd same => by
            rw [p.body_eq hd ha same]; exact ⟨by omega, Nat.le_refl _⟩)]
          exact earlier a ha low row
        · have miss := p.withTable_absent base db initial t (n+1) i row
            (fun a ha h => hit ⟨a, ha, h⟩)
          rw [p.withTable_succ] at miss
          rw [miss]
    rw [← params] at totalLeaf
    have simple := totalLeaf
    simp only [Query.totalLeaf, Bool.and_eq_true, Option.isNone_iff_eq_none] at simple
    obtain ⟨⟨⟨⟨⟨single, _⟩, _⟩, _⟩, _⟩, _⟩ := simple
    cases b with
    | mk i reader query children lowest height =>
      change children = .nil at leaf
      subst children
      change query.compound = none at single
      cases query
      cases single
      simp only [Occurrences.run, List.head?_cons, Option.join_some,
        Occurrences.queries, List.zip_nil_left]
      apply Query.totalLeaf_guarantees ctx db initial _ _ _ _ _ certain safe totalLeaf true
      rfl

/-- An available valid answer guaranteed to end successfully has a ranking. Its selected
input has no fault for any pick. -/
private theorem fault_of_guarantee (o : Option NestedResult) (pick : Option (List Value))
    (ready : RunEnd.done.Guarantees o) (valid : o.all (·.valid) = true) :
    (expressionInput o pick).fault = .none := by
  obtain ⟨r, rfl, success⟩ := ready
  obtain ⟨done_, ranked⟩ := success valid
  simp [expressionInput, ranked rfl, done_]

/-- If {name}`ExpressionRoot.totalReads` passes, every valid table has successful reads
at each descriptor height on every row. An empty descriptor list requires nothing. Induct
on height, apply the body guarantee and use entry validity or sample validity at the key. -/
theorem ExpressionRoot.readsSucceed_of_total {q : Query} (p : ExpressionRoot q)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (total : p.totalReads base db initial = true) (t : ExpressionTable p)
    (valid : t.Valid base db initial) : p.ReadsSucceed base db initial t := by
  intro b mem row
  induction n : b.height using Nat.strongRecOn generalizing b row with
  | ind n ih =>
    let ls := p.levels base db initial t b.height
    have ready := body_guarantees p base db initial t b mem row
    have g (c : b.tree.Cert) : RunEnd.done.Guarantees (b.run ls db initial (b.cells row) c) :=
      ready c (fun a ha low other => ih a.height (by omega) a ha other rfl) total
    rw [← n]
    unfold read
    split
    · rename_i e he
      have key := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at key
      have same := p.body_eq (a := p.expansion.bodies[e.body]) (List.getElem_mem ..) mem key.1
      have entry := (valid.2 e (List.mem_of_find?_eq_some he)).2.1
      apply fault_of_guarantee
      · rw [← same] at g
        rw [← key.2] at g
        exact g e.inner
      · rw [← same]
        exact entry
    · split
      · rename_i a ha
        have same := p.body_eq (List.mem_of_find?_eq_some ha) mem
          (by simpa using List.find?_some ha)
        subst a
        exact fault_of_guarantee _ _ (g _) (ExpressionBody.valid_sample ..)
      · rfl

end Belay.Sqlite.Model.Resolved
