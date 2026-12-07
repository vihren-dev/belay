import SuccessBalanceExpansion

/-! The public output of the corrected balance guard uses its fault-free block run. -/

set_option doc.verso true
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Belay.Sqlite.Model.Resolved

namespace BalanceExample

/-- For each table found at the given position, a scalar read of its unfiltered COUNT
passes {name}`ExpressionBody.fixed` at every enclosing row in any context.
Proof sketch: The scan supplies the table. The ungrouped count has one group and one cell,
so every possible first cell is the same. -/
private theorem count_fixed (ctx : EvalContext) (db : Model.Database) (pos : Nat) (t : Table)
    (name : String)
    (found : db.table pos = some t) (idx height : Nat) (lowest : Option Nat)
    (row : List Value) :
    (ExpressionBody.fixed ⟨idx, .scalar, Query.countOf [.first pos] none name,
      .nil, lowest, height⟩ ctx db none row) = true := by
  let q := Query.countOf [.first pos] none name
  have join (seed : SourceRows) : q.joinOccurrences ctx db none q.sources [] seed =
      some (.ok (QuerySource.joinTable ctx seed (.first pos) t)) := by
    simp [q, Query.joinOccurrences, QuerySource.join, Query.countOf, QuerySource.first, found]
  have rank (rows : GroupRows) : ∃ v, q.tieGroupRows ctx rows = [[[v]]] := by
    unfold Query.tieGroupRows Query.uniqueRecords
    rw [records_ungrouped ctx (query := q) rfl rfl rfl]
    exact ⟨_, rfl⟩
  let body : ExpressionBody := ⟨idx, .scalar, q, .nil, lowest, height⟩
  let cells := outerCells q.outer ((body.cells row).getD [])
  let seed : SourceRows := {rows := [cells], width := cells.length, outer := cells, fault := .none}
  obtain ⟨v, h⟩ := rank (QuerySource.joinTable ctx seed (.first pos) t).rows
  have block : q.onlyBlockRanking ctx db none seed [] (fun _ => some []) =
      some [Bags.Bag.ofList [[v]]] := by
    change (do let .ok src ← q.joinOccurrences ctx db none q.sources [] seed | none
               if q.listableOn ctx src.rows then
                 Bags.Ranked.certainWindow 0 none (q.tieGroupRows ctx src.rows)
               else none) = _
    rw [join]
    change Bags.Ranked.certainWindow 0 none (q.tieGroupRows ctx _) = _
    rw [h]
    rfl
  have ranking : body.tree.onlyRankings ctx db none (some ((body.cells row).getD [])) =
      some [[Bags.Bag.ofList [[v]]]] := by
    change (do let r ← q.onlyBlockRanking ctx db none seed [] (fun _ => some [])
               pure [r]) = _
    rw [block]; rfl
  change body.fixed ctx db none row = true
  have admits (reads : Bool) : body.tree.admits ctx db none
      (some ((body.cells row).getD [])) reads = true := by cases reads <;> rfl
  unfold ExpressionBody.fixed
  simp only [show (body.reader == .existence) = false from rfl, Bool.false_and,
    Bool.false_eq_true, ite_false, admits, ranking]
  simp [body, Bags.Ranked.canon, Bags.Ranked.canonGroupOfList, Bags.Ranked.allEqual,
    Bags.stableSort, Bags.insertStable, Certificates.allEqual]

/-- At every positive depth, the four guard bodies pass the fixed-observation check on all
expressions and rows if the ledger exists. The three EXISTS reads observe emptiness and
{name}`count_fixed` gives the scalar read. Each body has no further reads. -/
private theorem all_reads (pos i : Nat) (t : CatalogTable) (c : CatalogColumn) (db : Model.Database)
    (table : Table) (found : db.table pos = some table) (base : EvalContext)
    (p : ExpressionRoot (Query.selectOneWhere guardCondition))
    (shape : p.expansion = guardExpansion pos i t c)
    (old : Bool) (remaining : Nat) (ctx : EvalContext) (es : List Expr) (rows : GroupRows) :
    p.checkBodies base db none false old (remaining + 1) ctx es rows = true := by
  unfold ExpressionRoot.checkBodies
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  intro b mem
  right
  intro cells _
  have each (body : ExpressionBody) (belongs : body ∈ p.expansion.bodies) :
      (∀ ctx row, body.fixed ctx db none row = true) ∧
      (∀ ctx lower outer check, body.tree.checkReads db none check ctx lower outer = true) := by
    rw [shape] at belongs
    simp only [guardExpansion, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with rfl | rfl | rfl | rfl
    all_goals constructor
    all_goals first | intro ctx row; exact count_fixed ctx db pos table _ found _ _ _ row
                    | intros; rfl
  obtain ⟨fixed, quiet⟩ := each b mem
  simp [fixed, quiet]

/-- For each ledger found at its position, if the raw guard run is ready, dispatch
keeps it. This holds for every evaluation context and every cents column.
Proof sketch: {name}`guard_expansion` identifies the linked bodies. Each read is fixed,
and the root is listable. An absent link uses the block evaluator. -/
theorem guard_dispatch (pos i : Nat) (t : CatalogTable) (c : CatalogColumn) (db : Model.Database)
    (table : Table) (found : db.table pos = some table) (ctx : EvalContext)
    (ran : SourceRows × QueryRun)
    (ready : (Query.selectOneWhere guardCondition).readyWith (guardQueries pos i t c)
      ctx (some ran) = true) :
    (Query.selectOneWhere guardCondition).nestedAnswer (guardQueries pos i t c) ctx db none
      (some ran) = none := by
  let q := Query.selectOneWhere guardCondition
  unfold Query.nestedAnswer
  split
  · rename_i p h
    have same := (q.readerRoot?_some h).1
    have linked := p.linked
    rw [same, guard_expansion] at linked
    have shape := (Option.some.inj linked).symm
    apply p.answer_of_fixed ctx db none ran (same ▸ ready)
      (Query.source_none _ _ _ rfl) (by rfl)
    · rw [shape]; rfl
    · have all : p.checkBodies ctx db none false true p.subs.length = fun _ _ _ => true := by
        funext a b d
        have len : p.subs.length = 4 := by rw [same]; rfl
        rw [len]
        exact all_reads pos i t c db table found ctx p shape true 3 a b d
      rw [all]
      change (Occurrences.cons q p.expansion.children .nil).checkReads .. = true
      rw [shape]; rfl
  · rfl

end BalanceExample
