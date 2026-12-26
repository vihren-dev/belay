import Belay

set_option doc.verso true
namespace Belay.Sqlite.Model.Resolved

/-- Two contexts with identical primitive observations give the same base joins when
every join expression is free from expression subqueries. -/
theorem join_base_context {a b : EvalContext} (db : Database) (before : Option Database)
    (agree : ∀ row node, node.namesSubquery = false → Expr.ReadsAgree a b row row node)
    (q : Query) (plain : q.withoutExpressionSubqueries = true)
    (base : q.sources.all (!·.source.isSubquery)) (seed : SourceRows) :
    q.sources.foldlM (QuerySource.join a db before) seed =
      q.sources.foldlM (QuerySource.join b db before) seed := by
  have step (j : QuerySource) (hjmem : j ∈ q.sources) (s : SourceRows) :
      j.join a db before s = j.join b db before s := by
    have eq (e : Expr) (em : e ∈ j.expressions) (row) : e.eval a row = e.eval b row := by
      have m : e ∈ q.expressions := List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨j, ‹j ∈ q.sources›, ‹e ∈ j.expressions›⟩))
      have clean := List.any_eq_false.mp (Bool.not_eq_true' .. |>.mp plain) e m
      exact congrArg Prod.fst (Expr.evaluate_congr a b row row _ (agree row) e
        (Bool.eq_false_iff.mpr clean)).1
    have sameMatch : j.matches a = j.matches b := by
      funext row
      cases h : j.condition with
      | none => simp [QuerySource.matches, h]
      | some e =>
        have mem : e ∈ j.expressions := List.mem_append_right _ (by simp [h])
        simp [QuerySource.matches, h, eq e mem]
    have single (w rs) : joinRow a j w rs = joinRow b j w rs := by
      funext row
      have m (row) : joinMatches a row j rs = joinMatches b row j rs := by
        simp only [joinMatches, sameMatch]
      cases h : j.kind <;> simp only [joinRow, h, m] <;> (split <;> simp_all)
    have joined (s : SourceRows) (w rs) :
        joinRows a s.width s.rows j w rs s.outer = joinRows b s.width s.rows j w rs s.outer := by
      cases h : j.kind <;> simp only [joinRows, h, single, unmatchedRight, sameMatch]
    have tbl : QuerySource.joinTable a s j = QuerySource.joinTable b s j := by
      funext t; simp only [QuerySource.joinTable, joined]
    have same := List.all_eq_true.mp base j ‹j ∈ q.sources›
    cases hj : j.source with
    | subquery i w => simp [hj, Source.isSubquery] at same
    | table _ | rowidTable _ | initialTable _ | pragma _ =>
      simp only [QuerySource.join, hj, tbl, joined]
    | each json path =>
      have jsonMem : json ∈ j.expressions := by simp [QuerySource.expressions, hj]
      cases hp : path with
      | none => simp only [QuerySource.join, hj, hp, Option.map_none, eq json jsonMem, single]
      | some e =>
        have em : e ∈ j.expressions := by simp [QuerySource.expressions, hj, hp]
        simp only [QuerySource.join, hj, hp, Option.map_some, eq json jsonMem, eq e em, single]
  suffices ∀ js : List QuerySource, (∀ j ∈ js, j ∈ q.sources) → ∀ s,
      js.foldlM (QuerySource.join a db before) s = js.foldlM (QuerySource.join b db before) s by
    exact this _ (fun _ m => m) _
  intro js; induction js with
  | nil => intros; rfl
  | cons j js ih =>
    intro mem s
    simp only [List.foldlM, step j (mem _ (by simp)) s]
    exact congrArg _ (funext fun s => ih (fun x h => mem x (by simp [h])) s)
end Belay.Sqlite.Model.Resolved
