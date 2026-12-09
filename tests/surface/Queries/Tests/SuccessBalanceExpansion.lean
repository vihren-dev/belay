import SuccessBalanceSyntax

/-! The three EXISTS reads and the scalar COUNT read of the balance guard. -/

set_option doc.verso true
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Belay.Sqlite.Model.Resolved

namespace BalanceExample

/-- The four independent leaf reads of {name}`balanceGuard`, in statement order. -/
def guardExpansion (pos i : Nat) (t : CatalogTable) (c : CatalogColumn) : ExpressionExpansion :=
  ⟨.nil, [⟨0, .existence, rangeQuery pos i c, .nil, none, 0⟩,
      ⟨1, .scalar, Query.countOf [.first pos] none "count(*)", .nil, none, 0⟩,
      ⟨2, .existence, metadataQuery t.infoRows (nameResolved (bytes! "account")), .nil, none, 0⟩,
      ⟨3, .existence, metadataQuery t.infoRows typedResolved, .nil, none, 0⟩], none, 1⟩

/-- For every ledger position, cents index, table shape and column, the linker gives
{name}`guardExpansion` for the balance guard. Its root has no structural children.
Proof sketch: Expand the four indices. Each visit ends at a leaf with no enclosing cells. -/
theorem guard_expansion (pos i : Nat) (t : CatalogTable) (c : CatalogColumn) :
    (Query.selectOneWhere guardCondition).expressionExpansion? (guardQueries pos i t c) =
      some (guardExpansion pos i t c) := by
  unfold Query.expressionExpansion?
  rw [show (Query.selectOneWhere guardCondition).link? (guardQueries pos i t c) = none from rfl]
  let subs := guardQueries pos i t c
  change (Query.selectOneWhere guardCondition).expandReaders? subs 4 = _
  rw [Query.expandReaders?]
  have leaf (q : Query) (readers : ∀ f, q.anyReader f = false)
      (noEdges : q.childIndices = []) (noJoins : q.sources.any
        (fun j => j.condition.any (·.any Expr.namesSubquery)) = false)
      (names : q.names.length == q.columns.length) (plain : q.compound = none)
      (independent : q.outer = 0) : q.expandReaders? subs 3 = some ⟨.nil, [], none, 0⟩ := by
    rewrite [Query.expandReaders?]
    simp only [readers, noEdges, noJoins, names, plain, Bool.false_eq_true, ite_false,
      independent]
    change some (⟨.nil, [], Option.filter (fun k => decide (k < 0)) _, 0⟩ : ExpressionExpansion) = _
    simp
  let visit := fun (n : Nat) => do
    let child ← subs[n]?
    return (n, child, ← child.expandReaders? subs 3)
  let visits := fun (n : Nat) => subs[n]?.map (fun child =>
    (n, child, (⟨.nil, [], none, 0⟩ : ExpressionExpansion)))
  have eq : visit = visits := by
    funext n
    match n with
    | 0 | 1 | 2 | 3 =>
      change (do let d ← Query.expandReaders? subs 3 _; pure (_, _, d)) = _
      rw [leaf _ (fun _ => rfl) rfl rfl rfl rfl rfl]; rfl
    | _+4 => rfl
  dsimp only
  unfold visit at eq
  erw [eq]
  rfl

end BalanceExample
