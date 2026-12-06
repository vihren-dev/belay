import Belay.Sqlite.Model.Queries.Select.ExprAnyLaws
import Belay.Sqlite.Model.Schema.Dispatch.NestedRun
import Belay.Sqlite.Model.Queries.Evaluation.NestedQuery

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- On every row, an expression without an indexed reader passes the softened-read test.
A node that reads a softened input necessarily names a subquery. -/
theorem Expr.readsSoftened_of_plain (ctx : EvalContext) (row : List Value) {e : Expr}
    (plain : e.any Expr.namesSubquery = false) : e.readsSoftened ctx row = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  apply Bool.noConfusion (plain.symm.trans (Expr.any_mono _ Expr.namesSubquery ?_ e hit))
  intro n
  cases n <;> simp [Expr.namesSubquery]

/-- If {name}`Query.withoutExpressionSubqueries` holds, the block passes
the softened-read test on every source list. Each filter
or kept expression belongs to the query's expressions and therefore has no reader. -/
theorem Query.blockReadsSoftened_of_plain {q : Query} (plain : q.withoutExpressionSubqueries)
    (ctx : EvalContext) (rows : List (List Value)) : q.blockReadsSoftened ctx rows = false := by
  simp only [withoutExpressionSubqueries, Bool.not_eq_true', List.any_eq_false] at plain
  have clean {e : Expr} (mem : e ∈ q.expressions) (row : List Value) :=
    Expr.readsSoftened_of_plain ctx row (Bool.eq_false_iff.mpr (plain e mem))
  simp only [blockReadsSoftened, Bool.or_eq_false_iff, List.any_eq_false]
  constructor
  · intro row _ hit
    cases he : q.filter with
    | none => simp [he] at hit
    | some e => simp [he, clean (e := e) (by simp [expressions, he]) row] at hit
  · intro row _ hit
    obtain ⟨e, he, bad⟩ := List.any_eq_true.mp hit
    exact Bool.noConfusion ((clean (by simp [expressions, he]) row).symm.trans bad)

/-- When {name}`Query.withoutExpressionSubqueries` holds, the two block policies agree
for every seed, structural certificate and child list. The filter, retained expressions
and table-function arguments cannot name a softened input. -/
theorem Query.runBlockOccurrences_of_plain {q : Query} (plain : q.withoutExpressionSubqueries)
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
    exact plain e (by simp [expressions]; grind) reader
  simp [runBlockOccurrences, q.blockReadsSoftened_of_plain plain, sources]

/-- If every expression sort key is free of indexed reads, the table check gives the same
compound result for every input and choice. Each key passes the softened-read test on
the enclosing row, so the ranking flag depends only on the window and operand rankings. -/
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

end Belay.Sqlite.Model.Resolved
