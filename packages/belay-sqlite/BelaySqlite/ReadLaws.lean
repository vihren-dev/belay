import BelaySqlite.Read
import BelaySqlite.ReadDeliveryLaws
import BelaySqlite.ReadPageLaws

set_option doc.verso true

/-! Relate the interpreter at a checked block to a mathematical page.
The input includes the database, parameters and correlated environment.
The same proofs apply to a block reached as a subquery. -/

namespace BelaySqlite.Read
open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved BelayFoundations.Exec

/-- For any tie groups and any window, seeding the default sample
leaves exactly the same arrangements, including repeated rows.
Proof sketch: each middle slice is permuted within its original group.
Induct over the groups with the residual window. -/
theorem arranged_sampleTies (gs : List GroupRows) (skip keep : Nat) (xs : GroupRows) :
    Arranged (sampleTies gs skip keep) xs ↔ Arranged gs xs := by
  induction gs generalizing skip keep xs with
  | nil => rfl
  | cons g gs ih =>
    let le := fun (a b : List Value) => (compareRows a b).isLE
    have perm : (g.take skip ++ Bags.stableSort le ((g.drop skip).take keep) ++
        (g.drop skip).drop keep).Perm g := by
      rw [List.append_assoc]
      exact ((Bags.stableSort_perm le _).append_right _ |>.append_left _).trans
        (by rw [List.take_append_drop, List.take_append_drop])
    simp only [sampleTies, Arranged, perm.congr_right, ih, le]

variable (key : Decision) (db : Database) (ctx : EvalContext) (q : Query) (subs : List Query)
  (source : SourceRows)

/-- A reader of an installed occurrence sees precisely the bound answer.
Proof sketch: reduce the lookup at its own index. -/
theorem installed (i : Nat) (run : List Value → SubqueryRun) (row : List Value) :
    (install ctx i run).subqueries i row = run row := by
  simp [install]

/-- Every checked failure publishes the precise error on the original
image. No output order or representative is needed. Proof sketch: unfold
the two guards and the failure branch. -/
theorem failure (reason : RuntimeError) (src : q.source ctx db = some source)
    (plain : subqueriesPlain (q.nestedSubqueries subs))
    (ok : q.coveredWith subs || !q.refusesDistinct ctx source.rows (q.run ctx source.rows))
    (failed : check ctx q source (q.run ctx source.rows) = some (some reason)) :
    query key db ctx q subs = .ret (.error reason db) := by
  have guard : (!q.coveredWith subs && q.refusesDistinct ctx source.rows
      (q.run ctx source.rows)) = false := by
    cases h : q.coveredWith subs <;> simp_all
  simp [query, src, plain, guard, failed]

/-- The selected window of any listable block or settled compound.
Proof sketch: a compound reads its already bound terms. A simple block
passes the fixed-record check. Both finish at the same pagination rule. -/
theorem listed (rows : GroupRows) (fixed : q.compound.isSome || q.listableOn ctx rows) :
    produce key ctx q rows =
      let gs := ranking q (q.uniqueRecords ctx rows) true
      page key gs q.offset (q.limit.getD gs.flatten.length) := by
  cases h : q.compound with
  | none =>
    simp only [h, Option.isSome_none, Bool.false_or] at fixed
    simp [produce, h, block, fixed, emit]
  | some c => simp [produce, h, emit, Query.uniqueRecords]

/-- Exact joint output theorem for every checked, listable read. The
database and counts in the effect are fixed even when a page can vary.
Proof sketch: use the actual source and bindings, substitute the listed
producer and eliminate its intermediate end via the page theorem. -/
theorem query_exact (bound : Query) (u : World Public) (e : End Effect)
    (src : q.source ctx db = some source)
    (plain : subqueriesPlain (q.nestedSubqueries subs))
    (ok : q.coveredWith subs || !q.refusesDistinct ctx source.rows (q.run ctx source.rows))
    (ready : check ctx q source (q.run ctx source.rows) = some none)
    (window : q.bindWindow ctx.parameters = some bound)
    (fixed : bound.compound.isSome || bound.listableOn ctx source.rows) :
    allowed (query key db ctx q subs) u e ↔
      let gs := ranking bound (bound.uniqueRecords ctx source.rows) true
      ∃ xs, Arranged gs xs ∧
        e = .value (.rows ((xs.drop bound.offset).take (bound.limit.getD gs.flatten.length)) db) := by
  have guard : (!q.coveredWith subs && q.refusesDistinct ctx source.rows
      (q.run ctx source.rows)) = false := by
    cases h : q.coveredWith subs <;> simp_all
  simp only [query, src, plain, Bool.not_true, guard, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, ready, window, listed key ctx bound source.rows fixed, allowed_bind, Spec.bind]
  simp only [allowed_page]
  constructor
  · rintro ⟨_, ⟨xs, arr, rfl⟩, h⟩
    exact ⟨xs, arr, Eq.symm h⟩
  · rintro ⟨xs, arr, rfl⟩
    exact ⟨_, ⟨xs, arr, rfl⟩, rfl⟩

end BelaySqlite.Read
