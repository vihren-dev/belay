module

import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CanonicalGroupLaws
import Belay.Sqlite.Model.Bags.RankedLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! The default table and the choices permitted by the expression checker. -/

namespace Belay.Sqlite.Model.Resolved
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

