import Belay.Sqlite.Model.Query.Steps.MeaningOrderLaws
import Belay.Sqlite.Model.Query.Eval.SelectWindowRulesLaws
import Belay.Sqlite.Model.Query.Steps.BlockCertificateLaws
import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import Belay.Sqlite.Model.Query.Eval.QueryLaws
import Belay.Sqlite.Model.Query.Steps.MeaningWindowRulesLaws
import Belay.Sqlite.Model.Queries.Evaluation.UngroupedQueryRules
import Belay.Sqlite.Model.Queries.Evaluation.SelectProjectionRules

set_option doc.verso true

/-!
# The projection and aggregate rules over the meaning

The rules of the {lit}`project` and {lit}`aggregate` phases of {lit}`sql_select` for a result
that the meaning of a query block permits ({lit}`Query.meaningOn`). The records of a query
without aggregation do not read the certificate, so the projection rules have the conclusions
of the rules over the list ({lit}`Query.perm_of_mem_possibleResults_plain`,
{lit}`Query.mem_possibleResults_plain`). The row rule also holds for {lit}`SELECT DISTINCT`: the
kept records are records of the rows. The aggregate rules give the row of the one group with
some valid choice of the group ({lit}`GroupCertificate.Valid`), because an aggregate such as
{lit}`group_concat` can give a value for each arrangement of the group. They also hold with
{lit}`ORDER BY` and {lit}`DISTINCT`, which do not change one record.
-/

namespace Belay.Sqlite.Model.Bags.Bag

/-- For each comparison {lit}`same`, list {lit}`l` and row {lit}`x`: if {name}`firstOfEach`
keeps {lit}`x`, then {lit}`x` is a row of {lit}`l`. Proof sketch: induction on {lit}`l`; a step of
the fold keeps the kept rows and adds at most the next row. -/
theorem mem_of_mem_firstOfEach {α : Type} (same : α → α → Bool) {l : List α} {x : α}
    (kept : x ∈ firstOfEach same l) : x ∈ l := by
  have step : ∀ (l start : List α), x ∈ l.foldl (keepFirst same) start → x ∈ start ∨ x ∈ l := by
    intro l
    induction l with
    | nil => exact fun _ inStart => .inl inStart
    | cons head tail ih =>
      intro start member
      rcases ih _ member with inStart | inTail
      · unfold keepFirst at inStart
        split at inStart
        · exact .inl inStart
        · rcases List.mem_append.mp inStart with old | new
          · exact .inl old
          · exact .inr (List.mem_singleton.mp new ▸ List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ inTail)
  exact (step l [] kept).resolve_left List.not_mem_nil

end Belay.Sqlite.Model.Bags.Bag

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For each context, query that is not compound, source rows, certificate that is valid for them
and record of the evaluator with the certificate ({name}`Query.uniqueRecords`): the record is a
record of the rows that {lit}`WHERE` keeps with the certificate ({name}`records`). Proof sketch:
{lit}`SELECT DISTINCT` keeps records of its arrangement, and a valid arrangement is a permutation
of the records. -/
theorem Query.mem_records_of_mem_uniqueRecords {context : EvalContext} {query : Query}
    {rows : List (List Value)} {certificate : BlockCertificate} (simple : query.compound = none)
    (valid : certificate.Valid context query rows) {record : Record}
    (member : record ∈ query.uniqueRecords context rows certificate) :
    record ∈ records context query (filtered context query rows) certificate := by
  unfold Query.uniqueRecords at member
  rw [simple] at member
  cases distinctEq : query.distinct with
  | none => simpa [distinctEq] using member
  | some collations =>
    simp only [distinctEq] at member
    have inArranged := Bag.mem_of_mem_firstOfEach _ member
    cases arrangedEq : certificate.distinct with
    | none => simpa [arrangedEq] using inArranged
    | some arranged =>
      rw [arrangedEq, Option.getD_some] at inArranged
      exact (valid.2.1 arranged (by simp [arrangedEq])).2.2.subset inArranged

/-- For each context, query without aggregation, rows and certificate: the records with the
certificate ({name}`records`) are the records with the default certificate. Proof sketch: the
branch of {name}`records` without aggregation does not read the certificate. -/
theorem records_plain_certificate (context : EvalContext) {query : Query}
    (plain : query.aggregate = false) (rows : List (List Value)) (certificate : BlockCertificate) :
    records context query rows certificate = records context query rows := by
  unfold records
  simp [plain]

/-- Plain cardinality rule over the meaning: for each context, query that is not compound and
has no {lit}`DISTINCT` and no aggregation, query {lit}`bound` that {name}`Query.bindWindow` gives
for it with {lit}`OFFSET` 0 and no {lit}`LIMIT`, source rows, result that the meaning permits
({name}`Query.meaningOn`) and list {lit}`L` that the result permits: {lit}`L` is a permutation of
the result rows ({name}`Query.rowOutput`) of all the rows that {lit}`WHERE` keeps
({name}`filtered`). Proof sketch: {name}`Query.perm_of_meaningOn`; without aggregation and
{lit}`DISTINCT` the records do not read the certificate ({name}`records_plain_certificate`). -/
theorem Query.perm_of_meaningOn_plain {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} {L : List (List Value)}
    (simple : query.compound = none) (noDistinct : query.distinct = none)
    (plain : query.aggregate = false) (found : query.bindWindow context.parameters = some bound)
    (offset : bound.offset = 0) (limit : bound.limit = none)
    (permitted : query.meaningOn context (Bag.ofList rows) result) (arranged : result.arrange L) :
    L.Perm ((filtered context query rows).map (query.rowOutput context)) := by
  obtain ⟨certificate, -, perm⟩ :=
    Query.perm_of_meaningOn simple found offset limit permitted arranged
  rw [Query.uniqueRecords, simple, noDistinct, records_plain_certificate context plain] at perm
  exact records_outputs_plain context plain _ ▸ perm

/-- Plain row rule over the meaning: for each context, query that is not compound and has no
aggregation, source rows, result that the meaning permits ({name}`Query.meaningOn`) and row of the
bag of the rows of the result ({name}`Ranked.toBag`): some source row is in the rows, the
{lit}`WHERE` condition, if any, is true for it, and the row is its result row
({name}`Query.rowOutput`). The rule holds also for {lit}`SELECT DISTINCT`.
Proof sketch: the row is in a list of the result, so it is the row of a record of some valid
certificate ({name}`Query.exists_sorted_of_meaningOn`), which is a record of a kept row
({name}`Query.mem_records_of_mem_uniqueRecords`, {name}`records_outputs_plain`). -/
theorem Query.mem_meaningOn_plain {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} (simple : query.compound = none)
    (plain : query.aggregate = false) (permitted : query.meaningOn context (Bag.ofList rows) result)
    {row : List Value} (inResult : row ∈ result.toBag) :
    ∃ source ∈ rows, query.filter.all (fun condition => truthy (condition.eval context source)) =
      true ∧ row = query.rowOutput context source := by
  obtain ⟨bound, found, -⟩ := id permitted
  obtain ⟨L, arranged, inList⟩ := Ranked.exists_arrange_of_mem_toBag inResult
  obtain ⟨certificate, valid, sorted, perm, -, rfl⟩ :=
    Query.exists_sorted_of_meaningOn simple found permitted arranged
  obtain ⟨record, inSlice, rfl⟩ := List.mem_map.mp inList
  have inRecords := Query.mem_records_of_mem_uniqueRecords simple valid
    (perm.subset ((slice_sublist _ _ _).subset inSlice))
  rw [records_plain_certificate context plain] at inRecords
  have output := List.mem_map_of_mem (f := Prod.fst) inRecords
  rw [records_outputs_plain context plain] at output
  obtain ⟨source, kept, same⟩ := List.mem_map.mp output
  exact ⟨source, ((mem_filtered context query rows source).mp kept).1,
    ((mem_filtered context query rows source).mp kept).2, same.symm⟩

end Belay.Sqlite.Model.Resolved
