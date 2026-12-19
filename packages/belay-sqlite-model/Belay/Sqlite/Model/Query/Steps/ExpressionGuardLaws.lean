module

public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CanonicalLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws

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

/-! The default table and the choices permitted by the expression checker. -/

open Bags

/-- The check passes exactly for valid tables. This follows from decidability of validity. -/
theorem ExpressionTable.valid_iff {q : Query} {root : ExpressionRoot q}
    (table : ExpressionTable root) (base : EvalContext) (db : Database)
    (initial : Option Database) :
    table.valid base db initial = true ↔ table.Valid base db initial := by exact decide_eq_true_iff

/-- The empty table is valid on every input. Its keys are distinct and it supplies no entries. -/
theorem ExpressionTable.valid_nil {q : Query} (root : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) :
    ExpressionTable.Valid (root := root) [] base db initial := by simp [Valid]

/-- The sample is valid for every statement, context and database pair. The empty table is
valid. The structural sample passes at every depth, including when a lookup has no result. -/
theorem ExpressionRoot.valid_sample {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) : p.Valid base db initial p.sample := by
  refine ⟨ExpressionTable.valid_nil .., ?_⟩
  unfold run
  split
  · have ok := p.tree.valid_sample base db initial none
    simpa only [Occurrences.valid, tree, Occurrences.run, Occurrences.sample, List.all_cons,
      List.all_nil, Bool.and_true, sample, List.head?_cons, Option.join_some] using ok
  · let levels := p.levels base db initial [] p.subs.length
    let ctx := { levels.headD base with aggregates := base.aggregates }
    have ok := p.tree.valid_sample ctx db initial none (some levels.tail)
    simpa only [Occurrences.valid, tree, Occurrences.run, Occurrences.sample, List.all_cons,
      List.all_nil, Bool.and_true, run, sample, List.head?_cons, Option.join_some] using ok

/-- Every valid statement certificate gives a ranking and ends successfully.
An unavailable run for any valid certificate excludes universal success. -/
def ExpressionRoot.AllSucceed {q : Query} (root : ExpressionRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) : Prop :=
  ∀ c, root.Valid ctx db initial c → ∃ r, root.run ctx db initial c = some r ∧
    r.hasRanking = true ∧ r.ending = .done

/-- The check passes exactly when the certificate is valid and supplies a successful
ranking in the requested canonical form. Inspect the optional run and split the
Boolean tests. An unavailable run fails for every requested ranking. -/
theorem ExpressionRoot.check_iff {q : Query} (root : ExpressionRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) (wanted : Ranked (List Value)) :
    root.check ctx db initial c wanted = true ↔ root.Valid ctx db initial c ∧
      ∃ r, root.run ctx db initial c = some r ∧ r.hasRanking = true ∧ r.ending = .done ∧
        Ranked.canon (r.groups.map Bag.ofList) = wanted.canon := by
  cases h : root.run ctx db initial c <;>
    simp [check, Valid, h, Bool.and_eq_true, ExpressionTable.valid_iff, and_assoc]

/-- Every selection gives a permutation of the input. If the member exists, erasing and
prepending it moves one copy. Otherwise the list stays in its original order. -/
theorem selectFirst_perm {α : Type} [DecidableEq α] (rows : List α) (pick : Option α) :
    (selectFirst rows pick).Perm rows := by
  cases pick with
  | none => exact .refl _
  | some x =>
    simp only [selectFirst]
    split
    · exact (List.perm_cons_erase ‹x ∈ rows›).symm
    · exact .refl _

/-- For every arrangement, moving a member of the first group to the front of an arrangement preserves that
arrangement's ranking. An absent pick keeps every arrangement. A present pick must belong
to the first group. Split the arrangement at the group boundary and move the row
inside the first part. -/
theorem arrange_selectFirst {α : Type} [DecidableEq α] {rank : Ranked α} {rows : List α}
    (ordered : rank.arrange rows) {pick : Option α}
    (allowed : ∀ x ∈ pick, ∃ g ∈ rank.head?, x ∈ g) :
    rank.arrange (selectFirst rows pick) := by
  cases pick with
  | none => exact ordered
  | some x =>
    obtain ⟨g, head, member⟩ := allowed x rfl
    cases rank with
    | nil => contradiction
    | cons h hs =>
      cases head
      rw [Ranked.arrange_cons_apply] at ordered ⊢
      obtain ⟨front, arranged, tail, later, rfl⟩ := ordered
      rw [Bag.arrange_iff] at arranged
      subst g
      have inside : x ∈ front := Bag.mem_ofList.mp member
      refine ⟨selectFirst front (some x), Bag.arrange_ofList_iff.mpr (selectFirst_perm ..),
        tail, later, ?_⟩
      simp [selectFirst, inside, List.erase_append_left]

/-- For every list of groups and every pick that satisfies {name}`scalarPickValid`, the
flattened groups with the selected row first arrange the ranking of the group bags.
An absent pick keeps the original list. The input rows already arrange that ranking. Its canonical form permits the same
arrangements, and the pick belongs to the first group of that form when it is present. -/
theorem scalarPickValid_arrange {α : Type} [DecidableEq α] {groups : List (List α)}
    {pick : Option α} (valid : scalarPickValid groups pick) :
    Ranked.arrange (groups.map Bag.ofList) (selectFirst groups.flatten pick) := by
  let rank : Ranked α := groups.map Bag.ofList
  rw [← Ranked.arrange_canon rank]
  apply arrange_selectFirst (by rw [Ranked.arrange_canon]; exact Ranked.arrange_map_ofList _)
  intro x hx
  cases hx
  unfold scalarPickValid at valid
  cases h : (Ranked.canon (groups.map Bag.ofList)).head? with
  | none => simp [h] at valid
  | some g => exact ⟨g, rfl, by simpa [h] using valid⟩
end Belay.Sqlite.Model.Resolved
