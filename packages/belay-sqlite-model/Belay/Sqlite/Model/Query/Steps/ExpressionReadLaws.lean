module

public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import Belay.Sqlite.Model.Expressions.StructureLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedLaws

public section

set_option doc.verso true

/-! Each successful read of a valid expression table gives a permitted answer. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- All rows with the same normalized cells for a descriptor have the same table read.
Equal descriptor indices identify the same body in both table searches. -/
private theorem read_same {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) (lower : List EvalContext) (t : ExpressionTable p)
    {b : ExpressionBody} (mem : b ∈ p.expansion.bodies) {row other : List Value}
    (same : b.cells row = b.cells other) :
    p.read t db initial lower b.index row = p.read t db initial lower b.index other := by
  have eqs (a : ExpressionBody) (ha : a ∈ p.expansion.bodies) (idx : a.index = b.index) :
      a.cells row = a.cells other := p.body_eq ha mem idx ▸ same
  have pred : (fun e : ExpressionEntry p => let a := p.expansion.bodies[e.body]
      a.index == b.index && e.cells == a.cells row) =
      fun e => let a := p.expansion.bodies[e.body]
               a.index == b.index && e.cells == a.cells other := by
    funext e
    dsimp only
    let a := p.expansion.bodies[e.body]
    change (a.index == b.index && e.cells == a.cells row) =
      (a.index == b.index && e.cells == a.cells other)
    by_cases h : a.index = b.index
    · rw [eqs a (List.getElem_mem ..) h]
    · simp [show (a.index == b.index) = false from beq_eq_false_iff_ne.mpr h]
  unfold ExpressionRoot.read
  simp only [pred, Id.run, pure, Pure.pure]
  split
  · simp_all
  · rename_i he
    split
    · rename_i a ha
      rw [eqs a (List.mem_of_find?_eq_some ha) (by simpa using List.find?_some ha)]
    · simp_all

-- Matching an entry also checks the dependent certificate and reader pick.
set_option maxHeartbeats 600000 in
/-- For every valid table whose reads succeed at each checked height, its read function
is permitted at every depth. Match the supplied entry or sample. Above the checked height,
extra levels preserve the run and its validity. Short stacks supply the missing input. -/
theorem ExpressionRoot.permitted_reads {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n : Nat)
    (valid : t.Valid base db initial) (safe : p.ReadsSucceed base db initial t) :
    let ls := p.levels base db initial t n
    p.PermittedReads db initial ls (p.read t db initial ls) := by
  dsimp only
  constructor
  · intro i absent row
    exact p.withTable_absent base db initial t (n+1) i row absent
  intro b mem row
  refine ⟨fun _ h => read_same p db initial _ t mem h, ?_⟩
  let ls := p.levels base db initial t n
  have fault (enough : b.height < ls.length) :
      (p.read t db initial ls b.index row).fault = .none := by
    have hn : b.height ≤ n := by simp [ls, p.levels_length] at enough; omega
    rw [show p.read t db initial ls b.index row = _ from
      p.read_depth_eq base db initial t n b.height b.index row (fun a ha h =>
        by rw [p.body_eq ha mem h]; exact ⟨hn, Nat.le_refl _⟩)]
    exact safe b mem row
  change (if b.height ≥ ls.length then p.read t db initial ls b.index row = _ else
    ∃ rank rows, b.meaning ls db initial (b.cells row) rank ∧ rank.arrange rows ∧
      p.read t db initial ls b.index row = { rows, fault := .none, ending := .done })
  cases he : t.find? (fun e => let a := p.expansion.bodies[e.body]
      a.index == b.index && e.cells == a.cells row) with
  | some e =>
    simp only [ExpressionRoot.read, he, Id.run, pure, Pure.pure] at fault ⊢
    have key := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at key
    have body := p.body_eq (a := p.expansion.bodies[e.body]) (List.getElem_mem ..) mem key.1
    rw [← body] at fault ⊢
    rw [← key.2]
    have entry := valid.2 e (List.mem_of_find?_eq_some he)
    let b := p.expansion.bodies[e.body]
    apply ExpressionBody.permits_input b ls db initial e.cells e.inner _ _ rfl
    · by_cases enough : b.height ≤ n
      · rw [ExpressionBody.run_at_height p base db initial t b n enough]
        exact entry.2.1
      · have short : ¬b.height + 1 ≤ ls.length := by simp [ls, p.levels_length]; omega
        simp [ExpressionBody.run, short, guard, failure, bind, Option.bind]
    · intro r hr
      have enough : b.height ≤ n := by
        apply Classical.byContradiction
        intro h
        have short : ¬b.height + 1 ≤ ls.length := by simp [ls, p.levels_length]; omega
        simp [ExpressionBody.run, short, guard, failure, bind, Option.bind] at hr
      rw [ExpressionBody.run_at_height p base db initial t b n enough] at hr
      have picked := entry.2.2
      change b.reader.ValidPick e.pick (b.run _ db initial e.cells e.inner) at picked
      rw [hr] at picked
      exact ExpressionReader.arranges_pick b.reader e.pick r picked
    · exact fault
  | none =>
    cases ha : p.expansion.bodies.find? (·.index == b.index) with
    | some a =>
      have body := p.body_eq (List.mem_of_find?_eq_some ha) mem (by simpa using List.find?_some ha)
      subst a
      have evaluated : p.read t db initial ls b.index row =
          expressionInput (b.run ls db initial (b.cells row) b.tree.sample) none := by
        unfold ExpressionRoot.read; rw [he, ha]; rfl
      rw [evaluated] at fault ⊢
      apply ExpressionBody.permits_input b ls db initial (b.cells row) b.tree.sample none _ rfl
      · exact ExpressionBody.valid_sample ..
      · exact fun r _ => Ranked.arrange_map_ofList _
      · exact fault
    | none =>
      have ex : (p.expansion.bodies.find? (·.index == b.index)).isSome := by
        exact List.find?_isSome.mpr ⟨b, mem, by simp⟩
      simp [ha] at ex

/-! Readiness of an expression body with no nested sources. -/

/-- Joining any list of present table sources finds a state with the original fault.
Induct on the sources. A table join updates the rows and width. -/
private theorem join_present (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (js : List QuerySource) (seed : SourceRows)
    (present : js.all (QuerySource.presentTable db initial) = true) :
    ∃ src, q.joinOccurrences ctx db initial js [] seed = some (.ok src) ∧
      src.fault = seed.fault := by
  induction js generalizing seed with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons j js ih =>
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp present
    cases h : j.source <;> simp [QuerySource.presentTable, h] at here
    all_goals
      obtain ⟨tab, found⟩ := Option.isSome_iff_exists.mp here
      obtain ⟨src, joined, quiet⟩ := ih (j.joinTable ctx seed tab) rest
      exact ⟨src, by simpa [Query.joinOccurrences, h, QuerySource.join, found] using joined, quiet⟩

/-- If all allowed reads on a row are faultless and all read flags are certain, an
expression that uses only allowed indices reads no softened value. If it also has no fallible
call, it evaluates without fault. Replace the other reads with quiet inputs and apply
{name}`Expr.evaluate_congr` and {name}`Expr.fault_of_plain_at`. -/
private theorem quiet_expr (ctx : EvalContext) (allowed : Nat → Bool) (row : List Value)
    (e : Expr) (clean : e.any (fun n => n.reader?.any fun (i, _) => !allowed i) = false)
    (safe : ∀ i, allowed i = true → (ctx.subqueries i row).fault = .none)
    (certain : ctx.CertainAt row) :
    e.readsSoftened ctx row = false ∧
      (e.any Expr.isFallibleCall = false → (e.evaluate ctx row).2 = .none) := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hit
    have := Expr.any_mono _ (fun n => n.reader?.any fun (i, _) => !allowed i) (expression := e)
      (fun n => by cases n <;> simp [Expr.reader?] <;> grind) hit
    exact Bool.noConfusion (clean.symm.trans this)
  · let other := { ctx with subqueries := fun i r => if allowed i then ctx.subqueries i r
                                                      else {rows := [], fault := .none} }
    have eq := Expr.evaluate_congr ctx other row row
      (fun n => n.reader?.any fun (i, _) => !allowed i) (fun n ok => by
        apply Expr.readsAgree_of_lookup
        cases n <;> simp_all [Expr.reader?]) e clean
    rw [eq.1]
    apply Expr.fault_of_plain_at
    · rw [EvalContext.quietAt_iff]
      intro i
      by_cases h : allowed i = true <;> simp [other, h, safe]
    · rw [EvalContext.certainAt_iff] at certain ⊢
      intro i
      by_cases h : allowed i = true <;> simp [other, h, certain i]

/-- For any block, certificate and faultless seed, suppose the context has certain reads
and each allowed read is faultless on every row. If {name}`Query.totalLeaf` passes, the block
run with no child results exists for either table-read flag. Whenever its choices are valid,
it ends successfully with a ranking.
Join the present tables. The permitted reads pass the ranking guard and the block fault test. -/
theorem Query.totalLeaf_guarantees (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (seed : SourceRows) (c : BlockCertificate) (allowed : Nat → Bool)
    (quietSeed : seed.fault = .none) (certain : ctx.Certain)
    (safe : ∀ i, allowed i = true → ∀ row, (ctx.subqueries i row).fault = .none)
    (ok : q.totalLeaf db initial ctx.parameters allowed = true) (tableReads : Bool) :
    RunEnd.done.Guarantees (q.runBlockOccurrences ctx db initial seed c
      (fun _ => []) tableReads) := by
  simp only [Query.totalLeaf, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Option.isSome_iff_exists, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨simple, bound, binds⟩, sum⟩, present⟩, plain⟩, allowedReads⟩ := ok
  obtain ⟨src, joined, quiet⟩ := join_present ctx db initial q q.sources seed present
  have calm {e : Expr} (mem : e ∈ q.expressions ++ q.decidingOperands) (row : List Value) :=
    quiet_expr ctx allowed row e (Bool.eq_false_iff.mpr
      (List.any_eq_false.mp allowedReads e mem)) (fun i h => safe i h row) (certain.at row)
  have noSoft : q.blockReadsSoftened ctx src.rows = false := by
    simp only [Query.blockReadsSoftened, Bool.or_eq_false_iff, List.any_eq_false]
    constructor
    · intro row _ hit
      cases he : q.filter with
      | none => simp [he] at hit
      | some e => simp [he, (calm (e := e) (by simp [Query.expressions_eq, he]) row).1] at hit
    · intro row _ hit
      obtain ⟨e, mem, hit⟩ := List.any_eq_true.mp hit
      have inside : e ∈ q.expressions ++ q.decidingOperands := by
        rcases List.mem_append.mp mem with h | h <;> simp [Query.expressions_eq, h]
      simp [(calm inside row).1] at hit
  have noEach : q.sources.any (fun j => j.source.isEach &&
      j.expressions.any (·.any Expr.namesSubquery)) = false := by
    apply List.any_eq_false.mpr
    intro j mem
    have good := List.all_eq_true.mp present j mem
    cases h : j.source <;> simp_all [QuerySource.presentTable, Source.isEach_eq]
  unfold Query.runBlockOccurrences
  split
  · exact ⟨_, rfl, by simp⟩
  simp only [binds, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    bind, Option.bind, joined, pure, Pure.pure, List.all_nil, Option.isSome_some,
    noSoft, noEach, Bool.not_false, Bool.true_and, Bool.true_or, Option.map_some,
    Option.getD_some, ite_self]
  refine ⟨_, rfl, fun v => ⟨?_, fun _ => rfl⟩⟩
  have arr := BlockCertificate.arrangesGroups_of_valid ((BlockCertificate.valid_iff ..).mp v)
  obtain ⟨l, o, shape⟩ := Query.bindWindow_some _ q bound binds
  have plain' : bound.expressions.all (!·.any Expr.isFallibleCall) = true := by
    rw [shape, Query.expressions_window]; exact plain
  have faults (row : List Value) (_ : row ∈ [] :: src.rows) (e : Expr)
      (he : e ∈ bound.expressions) :
      (e.evaluate ctx row).2 = .none := by
    have mem : e ∈ q.expressions := by rwa [shape, Query.expressions_window] at he
    exact (calm (List.mem_append_left _ mem) row).2 (by simpa using List.all_eq_true.mp plain e mem)
  exact q.blockEnding_of_faultless ctx bound src c simple binds (by rw [shape]; exact sum)
    plain' faults (quiet.trans quietSeed) arr

end Belay.Sqlite.Model.Resolved
