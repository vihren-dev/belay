module

import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws

public section

set_option doc.verso true

/-! Relate the ranked witnesses of a child forest to the inputs that a parent consumes. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- A result can supply a ranking to its parent when both its choices and its inputs pass.
Missing data cannot witness a ranking. -/
def resultReady (answer : Option NestedResult) : Bool :=
  answer.any (fun r => r.valid && r.hasRanking)

/-- Read the selected ranking from an available answer. Use an empty placeholder when a
lookup failed. Only a ready input uses the placeholder-free list in a soundness proof. -/
def resultRank (answer : Option NestedResult) : Ranked (List Value) :=
  (answer.map NestedResult.ranked).getD []

/-- A certificate for a permitted ranking has valid choices. Where its inputs support a
ranking, that ranking equals the requested one. A missing result imposes no requirement. -/
def represents (answer : Option NestedResult) (rank : Ranked (List Value)) : Prop :=
  ∀ r ∈ answer, r.valid = true ∧ (r.hasRanking = true → r.ranked = rank)

/-- Selecting the head ranking and all remaining rankings is precisely selection of their
list in written order. Induction on the forest can use the two parts independently. -/
theorem select_cons_iff {α β : Type} (f : α → ND β) (a : α) (as : List α) (rs : List β) :
    ((a :: as).mapM f : ND (List β)) rs ↔
      ∃ r rest, rs = r :: rest ∧ f a r ∧ (as.mapM f : ND (List β)) rest := by
  simp only [List.mapM_cons, ND.bind_apply, ND.pure_apply]
  grind

/-- A represented list has the right length, and every available result has valid choices.
If all the inputs supply rankings, they give the represented list. Induct on the answers
and unpack the selected head and tail. -/
theorem represents_list {answers : List (Option NestedResult)} {rs : List (Ranked (List Value))}
    (selected : (answers.mapM represents : ND _) rs) :
    answers.length = rs.length ∧ answers.all (·.all (·.valid)) = true ∧
      (answers.all (·.any (·.hasRanking)) = true → answers.map resultRank = rs) := by
  induction answers generalizing rs with
  | nil =>
    change rs = [] at selected
    subst rs
    simp
  | cons a rest ih =>
    obtain ⟨r, tail, rfl, head, hs⟩ := (select_cons_iff ..).mp selected
    obtain ⟨len, valid, same⟩ := ih hs
    cases a with
    | none => simp [len, valid]
    | some a =>
      obtain ⟨v, represented⟩ := head a rfl
      simp [len, valid, resultRank, v, and_imp]
      exact fun provided later => ⟨represented provided, same (List.all_eq_true.mpr later)⟩

/-- If each use has an available result with ranking inputs, the optional traversal of its
rankings gives the list of {name}`resultRank` values. Inspect the results in order. -/
theorem mapM_ranked (uses : List (Query × Option NestedResult))
    (available : uses.all (fun (_, a) => a.any (·.hasRanking)) = true) :
    uses.mapM (fun u => u.2.map NestedResult.ranked) =
      some (uses.map (fun u => resultRank u.2)) := by
  induction uses with
  | nil => rfl
  | cons pair us ih =>
    obtain ⟨q, a⟩ := pair
    cases a <;> simp_all [List.mapM_cons, resultRank, bind, Option.bind]
    rw [ih available.2]

end Belay.Sqlite.Model.Resolved
