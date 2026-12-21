module

import Belay.Sqlite.Model.Bags.ArrangeLaws
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryJoins
import all Belay.Sqlite.Model.Query.Steps.DerivedSourceLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Steps.SourceKind

public section

set_option doc.verso true

/-! Relate the source fold on chosen child lists to the source fold on their rankings. -/

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- The selected row groups as bags. The rows for a parent are the concatenation of the groups. -/
def NestedResult.ranked (r : NestedResult) : Ranked (List Value) := r.groups.map Bag.ofList

/-- Forgetting ranks gives precisely the bag of the rows read by a parent, for every result.
The groups themselves witness an arrangement. -/
theorem NestedResult.rows_toBag (r : NestedResult) :
    Bag.ofList r.groups.flatten = r.ranked.toBag :=
  (Bag.arrange_iff ..).mp (Ranked.arrange_toBag (Ranked.arrange_map_ofList r.groups))

/-- If a source fold succeeds on a list of child results, each selected ranking gives the
same source bag in the meaning. Conversely that source bag is the only one permitted by
those rankings. This holds regardless of the ordering inside the child row lists.
Induct on the joins, using the bag law for each base or derived source. -/
theorem Query.joinMeanings_iff (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (sources : List QuerySource) (children : List (Query × Option NestedResult))
    (rs : List (Ranked (List Value))) (state found : SourceRows)
    (same : children.mapM (fun child => child.2.map NestedResult.ranked) = some rs)
    (ok : q.joinOccurrences ctx db initial sources children state = some (.ok found))
    (out : SourceBag) :
    joinMeanings ctx db initial sources rs state.toBag out ↔ out = found.toBag := by
  induction sources generalizing children rs state with
  | nil =>
    cases children <;> simp_all [joinOccurrences, joinMeanings]
  | cons j js ih =>
    cases h : j.source with
    | subquery index width =>
      cases children with
      | nil => simp [joinOccurrences, h] at ok
      | cons pair later =>
        obtain ⟨child, opt⟩ := pair
        cases opt with
        | none => simp [List.mapM_cons, bind, Option.bind] at same
        | some r =>
         simp only [List.mapM_cons, Option.map_some, bind, Option.bind] at same
         cases rest : later.mapM (fun child => child.2.map NestedResult.ranked) with
         | none => simp [rest] at same
         | some ranks =>
          simp [rest] at same
          subst rs
          simp only [joinOccurrences, h, bind, Option.bind, pure] at ok
          cases e : q.derivedEnding child r.ending <;> simp [e] at ok
          simp only [joinMeanings, h, Source.isSubquery, ↓reduceIte, ND.bind_apply]
          have joined : ∀ next,
              j.sourceMeaning ctx db initial state.toBag (fun _ => pure r.ranked) next ↔
            next = state.toBag.joinCandidates ctx j width r.ranked.toBag := fun next => by
              rw [QuerySource.sourceMeaning_derived_iff ctx db initial state.toBag j h]
              simp
          simp only [joined, exists_eq_left]
          rw [← r.rows_toBag, ← SourceRows.joinCandidates_toBag]
          exact ih _ _ _ rest ok
    | table _ | initialTable _ | each _ _ | pragma _ =>
      have plain : j.source.isSubquery = false := by simp [h, Source.isSubquery]
      simp only [joinOccurrences, h, bind, Option.bind] at ok
      cases step : j.join ctx db initial state with
      | none => simp [step] at ok
      | some next =>
        simp only [step] at ok
        have bag := join_toBag ctx db initial state j plain
        simp only [step, Option.map_some] at bag
        have joined : ∀ a, j.sourceMeaning ctx db initial state.toBag (fun _ _ => False) a ↔
            next.toBag = a := fun a => by
          exact (QuerySource.sourceMeaning_plain_iff ctx db initial state.toBag j plain _ a).trans
            (by rw [← bag, Option.some.injEq])
        simp only [joinMeanings, plain, Bool.false_eq_true, ↓reduceIte, ND.bind_apply, joined,
          exists_eq_left']
        exact ih _ _ _ same ok

end Belay.Sqlite.Model.Resolved
