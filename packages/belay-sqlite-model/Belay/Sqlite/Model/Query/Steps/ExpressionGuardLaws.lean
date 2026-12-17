module

import Belay.Sqlite.Model.Forms.ExprAnyLaws
import Belay.Sqlite.Model.Forms.TraversalLaws
import Belay.Sqlite.Model.Resolution.Select.QueryExpressionsLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun

public section

set_option doc.verso true

/-! The runs of nested queries when expression reads are absent or yield a ranking. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every context, row and expression, if no node satisfies {name}`Expr.namesSubquery`,
then {name}`Expr.readsSoftened` gives {lean}`false`. Each node that reads a softened input
satisfies {name}`Expr.namesSubquery`. -/
theorem Expr.readsSoftened_of_plain (ctx : EvalContext) (row : List Value) {e : Expr}
    (plain : e.any Expr.namesSubquery = false) : e.readsSoftened ctx row = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  apply Bool.noConfusion (plain.symm.trans (Expr.any_mono _ Expr.namesSubquery ?_ e hit))
  intro n
  cases n <;> simp [Expr.namesSubquery_step]

/-- For every query that satisfies {name}`Query.withoutExpressionSubqueries` and has
no deciding operand with a subquery, every context
and every list of source rows, {name}`Query.blockReadsSoftened` gives {lean}`false`.
Every filter and kept expression belongs to the query's checked expressions. -/
theorem Query.blockReadsSoftened_of_plain {q : Query} (plain : q.withoutExpressionSubqueries)
    (deciding : q.decidingReads = false)
    (ctx : EvalContext) (rows : List (List Value)) : q.blockReadsSoftened ctx rows = false := by
  simp only [withoutExpressionSubqueries, Bool.not_eq_true', List.any_eq_false] at plain
  have clean {e : Expr} (mem : e ∈ q.expressions) (row : List Value) :=
    Expr.readsSoftened_of_plain ctx row (Bool.eq_false_iff.mpr (plain e mem))
  simp only [blockReadsSoftened, Bool.or_eq_false_iff, List.any_eq_false]
  constructor
  · intro row _ hit
    cases he : q.filter with
    | none => simp [he] at hit
    | some e => simp [he, clean (e := e) (by simp [expressions_eq, he]) row] at hit
  · intro row _ hit
    obtain ⟨e, he, bad⟩ := List.any_eq_true.mp hit
    rcases List.mem_append.mp he with kept | operand
    · exact Bool.noConfusion ((clean (by simp [expressions_eq, kept]) row).symm.trans bad)
    · have cleanDeciding : q.decidingOperands.any (·.any Expr.namesSubquery) = false := deciding
      have h := Bool.eq_false_iff.mpr (List.any_eq_false.mp cleanDeciding e operand)
      exact Bool.noConfusion ((Expr.readsSoftened_of_plain ctx row h).symm.trans bad)

/-- For every query that satisfies {name}`Query.withoutExpressionSubqueries` and has
no deciding operand with a subquery, context,
database, optional initial database, seed, certificate and child computation,
{name}`Query.runBlockOccurrences` with the table-read flag set equals the same run with the
flag clear. Each filter, kept expression and table-function argument passes the guard. -/
theorem Query.runBlockOccurrences_of_plain {q : Query} (plain : q.withoutExpressionSubqueries)
    (deciding : q.decidingReads = false)
    (ctx : EvalContext) (db : Database) (initial : Option Database) (seed : SourceRows)
    (c : BlockCertificate) (children : Unit → List (Query × Option NestedResult)) :
    q.runBlockOccurrences ctx db initial seed c children true =
      q.runBlockOccurrences ctx db initial seed c children := by
  have sources : q.sources.any (fun j => j.source.isEach &&
      j.expressions.any (·.any Expr.namesSubquery)) = false := by
    simp only [withoutExpressionSubqueries, Bool.not_eq_true', List.any_eq_false] at plain
    apply List.any_eq_false.mpr
    intro j hj hit
    obtain ⟨e, he, reader⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hit).2
    exact plain e (by simp [expressions_eq]; grind) reader
  simp [runBlockOccurrences, q.blockReadsSoftened_of_plain plain deciding, sources]

/-- For every context, query, compound, enclosing row, operand list, block certificate
and operator choices, suppose no expression of any sort key contains a node that satisfies
{name}`Expr.namesSubquery`. Then {name}`Compound.runOccurrences` with the table-read flag
set equals the same run with the flag clear. Each key passes the guard on the enclosing row. -/
theorem Compound.runOccurrences_of_plain (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (Option NestedResult)) (block : BlockCertificate)
    (choices : CompoundChoices (compoundOperators cmp.rest))
    (plain : ∀ t ∈ q.orderBy, ∀ e ∈ t.key.expressions, e.any Expr.namesSubquery = false) :
    cmp.runOccurrences ctx q outer children block choices true =
      cmp.runOccurrences ctx q outer children block choices := by
  have clean : (q.orderBy.any fun t => t.key.expressions.any (·.readsSoftened ctx outer)) =
      false := by
    apply List.any_eq_false.mpr
    intro t ht bad
    obtain ⟨e, he, hit⟩ := List.any_eq_true.mp bad
    have good := Expr.readsSoftened_of_plain ctx outer (plain t ht e he)
    exact Bool.noConfusion (good.symm.trans hit)
  simp [runOccurrences, clean]

/-- For every context, database pair, block, seed, certificate and child computation, suppose
{name}`Query.runBlockOccurrences` with table reads enabled gives a result whose
{name}`NestedResult.hasRanking` is true. Disabling table reads gives the same result.
Inspect the window and source branches. After a successful join each ranking check passed. -/
theorem Query.runBlockOccurrences_of_ranked (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q : Query) (seed : SourceRows) (c : BlockCertificate)
    (children : Unit → List (Query × Option NestedResult)) {r : NestedResult}
    (ran : q.runBlockOccurrences ctx db initial seed c children true = some r)
    (ranked : r.hasRanking = true) :
    q.runBlockOccurrences ctx db initial seed c children = some r := by
  unfold runBlockOccurrences at ran ⊢
  by_cases skip : q.skipsDerived ctx = true
  · simpa only [skip, Bool.false_eq_true, ↓reduceIte] using ran
  simp only [skip, Bool.false_eq_true, ↓reduceIte] at ran ⊢
  by_cases mismatch : ((q.bindWindow ctx.parameters).isNone && q.directProjection) = true
  · simpa only [mismatch, Bool.false_eq_true, ↓reduceIte] using ran
  simp only [mismatch, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure] at ran ⊢
  cases h : q.joinOccurrences ctx db initial q.sources (children ()) seed with
  | none => simpa only [h] using ran
  | some res =>
    cases res with
    | error => simpa only [h] using ran
    | ok src =>
      simp only [h, Option.some.injEq] at ran
      subst r
      simp only [Bool.and_eq_true] at ranked
      simp only [ranked.1.1.1, ranked.1.1.2, ranked.1.2, ranked.2,
        Bool.and_true]

/-- For every context, query, compound, enclosing row, operand list and choices, suppose
{name}`Compound.runOccurrences` with table reads enabled gives a result whose
{name}`NestedResult.hasRanking` is true. Disabling table reads gives the same result.
The ranking flag requires both the operand rankings and the check of the sort keys to pass. -/
theorem Compound.runOccurrences_of_ranked (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (Option NestedResult)) (block : BlockCertificate)
    (choices : CompoundChoices (compoundOperators cmp.rest)) {r : NestedResult}
    (ran : cmp.runOccurrences ctx q outer children block choices true = some r)
    (ranked : r.hasRanking = true) :
    cmp.runOccurrences ctx q outer children block choices = some r := by
  unfold runOccurrences at ran ⊢
  split at ran
  · contradiction
  · rename_i h
    simp only [h, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq] at ran ⊢
    subst r
    simp only [Bool.and_eq_true] at ranked
    simp only [ranked.1.1, ranked.1.2, ranked.2, Bool.and_true]

end Belay.Sqlite.Model.Resolved
