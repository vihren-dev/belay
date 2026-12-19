module

import Belay.Sqlite.Model.Bags.ArrangeGroupsLaws
import Belay.Sqlite.Model.Bags.RankListsLaws
import Belay.Sqlite.Model.Bags.WindowListsLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.GroupRow
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Eval.SelectGroupLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.MeaningRowRulesLaws
import all Belay.Sqlite.Model.Query.Steps.RankedRun
import all Belay.Sqlite.Model.Query.Steps.RecordChoicesLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.RankedRun

public section

set_option doc.verso true

/-!
# The aggregate rules over the meaning

The rules of the {lit}`aggregate` phase of {lit}`sql_select` for a result that the meaning of an
aggregate query block without {lit}`GROUP BY` permits ({lit}`Query.meaningOn`): the result is one
group of one row, the row of the group of the kept rows with some valid choice of the group
({lit}`GroupCertificate.Valid`). The choice is necessary: {lit}`group_concat` gives a value for
each arrangement of the group, and the meaning permits each of them. Unlike the rules over the
list ({lit}`Query.mem_possibleResults_ungrouped`), the rules also hold with {lit}`ORDER BY` and
{lit}`DISTINCT`, which do not change one record.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For each context, aggregate query that is not compound and has no {lit}`GROUP BY` and no
{lit}`HAVING`, source rows and certificate that is valid for them: the records of the evaluator
with the certificate ({name}`Query.uniqueRecords`) are one record, the record of the rows that
{lit}`WHERE` keeps as one group with the choice of the certificate for that group
({name}`BlockCertificate.group`). This holds with and without {lit}`DISTINCT`.
Proof sketch: the one group is the kept rows ({name}`queryGroups_ungrouped`), which a query
without {lit}`HAVING` keeps; a valid arrangement before {lit}`DISTINCT` is a permutation of one
record, so it is the record. -/
theorem Query.uniqueRecords_ungrouped {context : EvalContext} {query : Query}
    {rows : List (List Value)} {certificate : BlockCertificate} (simple : query.compound = none)
    (aggregate : query.aggregate = true) (ungrouped : query.groupBy = [])
    (noHaving : query.having = none) (valid : certificate.Valid context query rows) :
    query.uniqueRecords context rows certificate = [query.groupRecord context
      (filtered context query rows) (certificate.group (filtered context query rows))] := by
  have found : records context query (filtered context query rows) certificate =
      [query.groupRecord context (filtered context query rows)
        (certificate.group (filtered context query rows))] := by
    unfold records
    simp [aggregate, queryGroups_ungrouped context ungrouped, Query.keepsGroup, noHaving]
  unfold Query.uniqueRecords
  rw [simple]
  cases distinctEq : query.distinct with
  | none => exact found
  | some collations =>
    cases arrangedEq : certificate.distinct with
    | none => simp only [Option.getD_none]; rw [found]; rfl
    | some arranged =>
      have perm := (valid.2.1 arranged (by simp [arrangedEq])).2.2
      rw [found, List.perm_singleton] at perm
      simp only [Option.getD_some, perm]
      rfl

/-- Ungrouped membership rule over the meaning: for each context, aggregate query that is not
compound and has no {lit}`GROUP BY` and no {lit}`HAVING`, query {lit}`bound` that
{name}`Query.bindWindow` gives for it with {lit}`OFFSET` 0 and no {lit}`LIMIT`, source rows and
result that the meaning permits ({name}`Query.meaningOn`): some choice of the group of the rows
that {lit}`WHERE` keeps is valid for that group ({name}`GroupCertificate.Valid`), and the result
is one group of one row, the row of that group with the choice ({name}`Query.groupRecord`). This
holds also when no row is kept, and for each {lit}`ORDER BY` and {lit}`DISTINCT`.
Proof sketch: the block completeness law gives a valid certificate whose ranked run is the result
({name}`Query.exists_certificate_of_meaningOn`); the records are one record
({name}`Query.uniqueRecords_ungrouped`), whose one tie group the window keeps
({name}`Ranked.arrangeGroups_single`); the choice of the group is valid
({name}`BlockCertificate.group_valid`). -/
theorem Query.mem_meaningOn_ungrouped {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} (simple : query.compound = none)
    (aggregate : query.aggregate = true) (ungrouped : query.groupBy = [])
    (noHaving : query.having = none) (found : query.bindWindow context.parameters = some bound)
    (offset : bound.offset = 0) (limit : bound.limit = none)
    (permitted : query.meaningOn context (Bag.ofList rows) result) :
    ∃ choice : GroupCertificate, choice.Valid context query (filtered context query rows) ∧
      result =
        [Bag.ofList [(query.groupRecord context (filtered context query rows) choice).1]] := by
  obtain ⟨certificate, valid, rfl⟩ := Query.exists_certificate_of_meaningOn simple permitted
  have entries : ∀ entry ∈ certificate.groups, entry.2.valid context query entry.1 = true :=
    fun entry member => (GroupCertificate.valid_iff ..).mpr (valid.1 entry member).2.2.2
  refine ⟨_, (GroupCertificate.valid_iff ..).mp (BlockCertificate.group_valid entries
    (filtered context query rows)), ?_⟩
  rw [Query.rankedRun, found, Option.map_some, Option.getD_some]
  obtain ⟨limitValue, offsetValue, rfl⟩ := Query.bindWindow_some _ query bound found
  simp only at offset limit
  simp only [Query.rankedResults, offset, limit]
  rw [Query.uniqueRecords_ungrouped (query := _) ?simple ?aggregate ?ungrouped ?noHaving ?valid]
  · rw [Ranked.rankLists_singleton, Ranked.arrangeGroups_single,
      Ranked.Equations.windowLists_cons]
    rfl
  all_goals assumption

/-- Ungrouped list rule over the meaning: for each context, query with the premises of
{name}`Query.mem_meaningOn_ungrouped`, source rows, result that the meaning permits and list
{lit}`L` that the result permits ({name}`Ranked.arrange`): some choice of the group of the rows
that {lit}`WHERE` keeps is valid for that group, and {lit}`L` is the one row of that group with
the choice ({name}`Query.groupRecord`). Proof sketch: the result is one group of one row
({name}`Query.mem_meaningOn_ungrouped`), which permits only the list of the row. -/
theorem Query.arrange_meaningOn_ungrouped {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} {L : List (List Value)}
    (simple : query.compound = none) (aggregate : query.aggregate = true)
    (ungrouped : query.groupBy = []) (noHaving : query.having = none)
    (found : query.bindWindow context.parameters = some bound) (offset : bound.offset = 0)
    (limit : bound.limit = none) (permitted : query.meaningOn context (Bag.ofList rows) result)
    (arranged : result.arrange L) :
    ∃ choice : GroupCertificate, choice.Valid context query (filtered context query rows) ∧
      L = [(query.groupRecord context (filtered context query rows) choice).1] := by
  obtain ⟨choice, valid, rfl⟩ := Query.mem_meaningOn_ungrouped simple aggregate ungrouped
    noHaving found offset limit permitted
  rw [Ranked.arrange_singleton, Bag.arrange_apply, Bag.ofList_eq_iff] at arranged
  exact ⟨choice, valid, List.perm_singleton.mp arranged⟩

end Belay.Sqlite.Model.Resolved
