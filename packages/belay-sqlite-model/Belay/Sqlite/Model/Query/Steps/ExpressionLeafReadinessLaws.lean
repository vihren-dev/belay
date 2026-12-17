module

import Belay.Sqlite.Model.Expressions.ExprCongruenceLaws
import Belay.Sqlite.Model.Expressions.PlainExprLaws
import Belay.Sqlite.Model.Forms.QuerySourceLaws
import Belay.Sqlite.Model.Resolution.Select.QueryExpressionsLaws
import all Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import all Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryJoins
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
public import Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
public import Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws

public section

set_option doc.verso true

/-! Readiness of an expression body with no nested sources. -/

namespace Belay.Sqlite.Model.Resolved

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
