module

import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ArrangeLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.RankedRun
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.RankedRun

public section

set_option doc.verso true

/-!
# The lists that a permitted result of a query block gives

The rules of the order and window phases of a query read the list {lit}`L` that a result gives
({lit}`Ranked.arrange`). For a result that the meaning of a query block permits
({lit}`Query.meaningOn`), {lit}`Query.exists_sorted_of_meaningOn` gives the form of {lit}`L`:
the window of {lit}`OFFSET` and {lit}`LIMIT` over a sorted permutation of the records of the
evaluator with some valid certificate. The certificate is necessary: for a query that is not
listable ({lit}`Query.listableOn`), the records of the default certificate can be different
from the records of the result. The law comes from the block completeness law
({lit}`Query.exists_certificate_of_meaningOn`) and from the laws of the bag module for the order
and the window ({lit}`Ranked.exists_sorted_of_arrange_windowLists`), not from the list of
{lit}`Query.possibleResults`.
-/

namespace Belay.Sqlite.Model.Bags.Ranked

variable {α β : Type} [BEq α] [LawfulBEq α]

/-- For each Boolean equality that agrees with equality, total and transitive order {lit}`le`,
window of {lit}`skip` and {lit}`keep`, projection {lit}`project`, list of arrangements, list
{lit}`l` and list {lit}`L`: if {lit}`L` is a list that the window of the tie groups of {lit}`l`
gives ({name}`windowLists` of {name}`arrangeGroups` of {name}`rankLists`, each group projected
and as a bag), then some {lit}`sorted` exists such that
- {lit}`sorted` is a permutation of {lit}`l`,
- each row of {lit}`sorted` comes before each later row by {lit}`le`, and
- {lit}`L` is the projection of the slice of {lit}`sorted` ({name}`slice`).

The arrangements of the tie groups are not read: they change the rows that the window takes, and
another sorted permutation gives the same rows.
Proof sketch: the projection commutes with the arrangement ({name}`arrange_map`); the window
lists are a result of the window of the bags of the groups ({name}`window_iff`,
{name}`arrangeGroups_ofList`); the lists of a window are the slices of the lists of the groups
({name}`window_arrange`), and these are the sorted permutations of {lit}`l`
({name}`arrange_rankLists`). -/
theorem exists_sorted_of_arrange_windowLists {le : α → α → Bool}
    (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (skip : Nat)
    (keep : Option Nat) (project : α → β) (arrangements : List (List α)) (l : List α)
    {L : List β}
    (arranged : arrange ((windowLists skip keep (arrangeGroups arrangements (rankLists le l))).map
      fun group => Bag.ofList (group.map project)) L) :
    ∃ sorted : List α, sorted.Perm l ∧ sorted.Pairwise (fun u v => le u v = true) ∧
      L = (slice skip keep sorted).map project := by
  have bags : ((windowLists skip keep (arrangeGroups arrangements (rankLists le l))).map
      fun group => Bag.ofList (group.map project)) = Ranked.map project
        ((windowLists skip keep (arrangeGroups arrangements (rankLists le l))).map
          Bag.ofList) := by
    simp [Ranked.map_groups, Function.comp_def]
  rw [bags, arrange_map, ND.map_apply] at arranged
  obtain ⟨M, windowed, rfl⟩ := arranged
  have inWindow : window skip keep ((rankLists le l).map Bag.ofList)
      ((windowLists skip keep (arrangeGroups arrangements (rankLists le l))).map Bag.ofList) :=
    (window_iff skip keep _ _).mpr ⟨_, arrangeGroups_ofList arrangements _, rfl⟩
  obtain ⟨N, groups, rfl⟩ := (congrFun (window_arrange skip keep
    ((rankLists le l).map Bag.ofList)) M).mp ⟨_, inWindow, windowed⟩
  obtain ⟨perm, pairwise⟩ := (arrange_rankLists le total trans l N).mp groups
  exact ⟨N, perm, pairwise, rfl⟩

end Belay.Sqlite.Model.Bags.Ranked

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- The order law over the meaning: for each context, query that is not compound, query
{lit}`bound` that {name}`Query.bindWindow` gives for it with the values of the context, source
rows, ranked result {lit}`result` that the meaning of the query on the bag of the rows permits
({name}`Query.meaningOn`), and list {lit}`L` that {lit}`result` permits
({name}`Ranked.arrange`): some certificate is valid for the rows
({name}`BlockCertificate.Valid`), and with it some {lit}`sorted` exists such that
- {lit}`sorted` is a permutation of the records of the evaluator with the certificate
  ({name}`Query.uniqueRecords`),
- each record of {lit}`sorted` comes before each later one by {name}`Query.recordOrder`, and
- {lit}`L` is the result rows of the records that the window of {lit}`bound` takes from
  {lit}`sorted` ({name}`Bags.slice` of {lit}`bound.offset` and {lit}`bound.limit`).

The law holds also for a query that is not listable. The fault and the overflow of the run of the
certificate are not stated.
Proof sketch: the block completeness law gives a valid certificate whose ranked run is the result
({name}`Query.exists_certificate_of_meaningOn`); its ranked run is the window of the tie groups
of the records ({name}`Query.rankedResults`), and
{name}`Ranked.exists_sorted_of_arrange_windowLists` gives the sorted permutation. -/
theorem Query.exists_sorted_of_meaningOn {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} {L : List (List Value)}
    (simple : query.compound = none) (found : query.bindWindow context.parameters = some bound)
    (permitted : query.meaningOn context (Bag.ofList rows) result) (arranged : result.arrange L) :
    ∃ certificate : BlockCertificate, certificate.Valid context query rows ∧
      ∃ sorted : List Record, sorted.Perm (query.uniqueRecords context rows certificate) ∧
        sorted.Pairwise (fun a b => query.recordOrder a b = true) ∧
        L = (Bags.slice bound.offset bound.limit sorted).map Prod.fst := by
  obtain ⟨certificate, valid, rfl⟩ := Query.exists_certificate_of_meaningOn simple permitted
  rw [Query.rankedRun, found, Option.map_some, Option.getD_some, Query.rankedResults] at arranged
  obtain ⟨sorted, perm, pairwise, rfl⟩ := Ranked.exists_sorted_of_arrange_windowLists
    bound.recordOrder_total bound.recordOrder_trans _ _ Prod.fst _ _ arranged
  obtain ⟨limit, offset, rfl⟩ := Query.bindWindow_some _ query bound found
  exact ⟨certificate, valid, sorted, perm, pairwise, rfl⟩

end Belay.Sqlite.Model.Resolved
