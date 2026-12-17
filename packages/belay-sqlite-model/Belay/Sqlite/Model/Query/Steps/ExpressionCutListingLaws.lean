module

import all Belay.Sqlite.Model.Query.Calm.SingleRanking
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.BlockListable
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionBodyListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionScalarListingLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedListingLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Steps.ExpressionBodyListings
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! Relate choices at a window cut to the possible lists of input rows. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- When the stack length is the body height plus one and the window lister succeeds,
a row list occurs exactly when it arranges a ranking permitted at the supplied key.
The fixed child rankings determine the source bag. The block listing law then gives
the possible tie orders, and the window selects a slice of each order. -/
theorem ExpressionBody.cutInputs_iff (b : ExpressionBody) (lower : List EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value)) (fuel : Nat)
    (depth : lower.length = b.height + 1) {inputs : List (List (List Value))}
    (listed : b.cutInputs lower db initial key fuel = some inputs) (rows : List (List Value)) :
    rows ∈ inputs ↔ ∃ rank, b.meaning lower db initial key rank ∧ rank.arrange rows := by
  cases lower with
  | nil => contradiction
  | cons ctx tail =>
    simp only [cutInputs] at listed
    obtain ⟨_, shape, listed⟩ := Option.bind_eq_some_iff.mp listed
    obtain ⟨ranks, fixed, listed⟩ := Option.bind_eq_some_iff.mp listed
    obtain ⟨_, equal, listed⟩ := Option.bind_eq_some_iff.mp listed
    obtain ⟨j, hj, listed⟩ := Option.bind_eq_some_iff.mp listed
    cases j with
    | error => contradiction
    | ok src =>
      obtain ⟨bound, hb, listed⟩ := Option.bind_eq_some_iff.mp listed
      obtain ⟨_, listable, listed⟩ := Option.bind_eq_some_iff.mp listed
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp listed
      cases eq
      simp [guard, failure, Bool.and_eq_true] at shape equal listable
      obtain ⟨simple, read⟩ := shape
      let cells := outerCells b.query.outer (key.getD [])
      let seed : SourceRows := ⟨[cells],cells.length,.none,cells⟩
      let ms := match tail with
        | [] => b.children.queries.map fun _ => (pure [] : ND (Ranked (List Value)))
        | next :: rest => b.children.meanings next db initial (some cells) (some rest)
      have chosen : (ms.mapM id : ND _) = pure ranks := by
        cases tail with
        | cons next rest => exact b.children.meanings_of_onlyRankings _ _ _ _ fixed
        | nil =>
          change some _ = some ranks at fixed
          cases fixed
          change ((b.children.queries.map fun _ => pure []).mapM id : ND _) = _
          induction b.children.queries <;> simp [*,List.mapM_cons]
      have join : joinMeanings ctx db initial b.query.sources ranks seed.toBag = pure src.toBag :=
        ND.ext (b.query.joinMeanings_iff ctx db initial _ _ ranks seed src equal hj)
      have block : b.query.blockOccurrenceMeaning ctx db initial seed.toBag ms =
          b.query.meaningOn ctx (Bag.ofList src.rows) := by
        simp only [Query.blockOccurrenceMeaning, read, Bool.false_eq_true, ↓reduceIte,
          chosen, pure_bind, join]
        rfl
      have body (r) : b.meaning (ctx :: tail) db initial key r ↔
          b.query.meaningOn ctx (Bag.ofList src.rows) r := by
        simp only [ExpressionBody.meaning, depth, Nat.sub_self, List.drop_zero, Nat.lt_succ_self,
          true_and, Occurrences.meanings, simple, List.mem_singleton, exists_eq_left]
        cases tail <;> exact Iff.of_eq (congrFun block r)
      have literal : bound.limitParameter = none := by
        obtain ⟨_, _, rfl⟩ := Query.bindWindow_some _ _ _ hb; rfl
      have certain := Query.blockMeaning_of_listable (Query.bound_simple hb simple) literal
        ((Query.listableOn_bound hb src.rows).trans listable)
      simp only [body, Query.meaningOn, hb, Option.some.injEq, exists_eq_left', certain,
        List.mem_eraseDups, List.mem_map, mem_groupOrders]
      rw [← ND.bind_apply, Ranked.window_arrange]
      simp [ND.map_apply, eq_comm]

/-- When the stack length is the body height plus one, every successful arrangement
listing gives exactly the arrangements of rankings permitted at the key. Apply the law
of the first successful test. -/
theorem ExpressionBody.inputArrangements_iff (b : ExpressionBody) (lower : List EvalContext)
    (db : Database) (initial : Option Database) (key : Option (List Value)) (fuel : Nat)
    (depth : lower.length = b.height + 1) {inputs : List (List (List Value))}
    (listed : b.inputArrangements lower db initial key fuel = some inputs) (rows) :
    rows ∈ inputs ↔ ∃ rank, b.meaning lower db initial key rank ∧ rank.arrange rows := by
  cases h : b.fixedInputs lower db initial key fuel with
  | none => exact b.cutInputs_iff _ _ _ _ _ depth (by simpa [inputArrangements,h] using listed) _
  | some xs =>
    obtain rfl : xs = inputs := by simpa [inputArrangements,h] using listed
    exact b.fixedInputs_iff _ _ _ _ _ depth h _

end Belay.Sqlite.Model.Resolved
