module

public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
public import Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Bags.DistinctLaws
import Belay.Sqlite.Model.Bags.RankLaws
import Belay.Sqlite.Model.Bags.WindowResultsLaws
import all Belay.Sqlite.Model.Query.Eval.AggregateRulesLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.PermittedRun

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

namespace Belay.Sqlite.Model

namespace Bags.Ranked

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

end Bags.Ranked

namespace Resolved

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

/-!
# The order and window rules over the meaning

The rules of the {lit}`order` and {lit}`window` phases of {lit}`sql_select` for a result that the
meaning of a query block permits ({lit}`Query.meaningOn`), in place of a member of
{lit}`Query.possibleResults`. Each rule has the conclusion of the rule over the list, with the
records of the evaluator for some valid certificate in place of the records of the default
certificate: for a query that is not listable, the records of a permitted result can come from
another certificate. The window premises read the query {lit}`bound` that
{lit}`Query.bindWindow` gives with the values of the context. For a query without window
parameters, {lit}`bound` is the query ({lit}`Query.bindWindow_literal`). Each rule comes from
the order law over the meaning ({lit}`Query.exists_sorted_of_meaningOn`) or from the
completeness law for a block ({lit}`Query.exists_certificate_of_meaningOn`).
-/

/-- Order rule over the meaning, without a window: for each context, query that is not compound,
query {lit}`bound` that {name}`Query.bindWindow` gives for it with {lit}`OFFSET` 0 and no
{lit}`LIMIT`, source rows, result that the meaning permits ({name}`Query.meaningOn`) and list
{lit}`L` that the result permits: some certificate is valid for the rows, and {lit}`L` is the
rows of a permutation of all the records of the evaluator with that certificate
({name}`Query.uniqueRecords`), in order by the {lit}`ORDER BY` terms ({name}`compareSort`).
Proof sketch: {name}`Query.exists_sorted_of_meaningOn`; the window of {lit}`OFFSET` 0 without
{lit}`LIMIT` takes all the records. -/
theorem Query.exists_sorted_perm_of_meaningOn {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} {L : List (List Value)}
    (simple : query.compound = none) (found : query.bindWindow context.parameters = some bound)
    (offset : bound.offset = 0) (limit : bound.limit = none)
    (permitted : query.meaningOn context (Bag.ofList rows) result) (arranged : result.arrange L) :
    ∃ certificate : BlockCertificate, certificate.Valid context query rows ∧
      ∃ ordered : List Record, ordered.Perm (query.uniqueRecords context rows certificate) ∧
        ordered.Pairwise (fun a b => (compareSort (query.orderBy.map fun term =>
          (term.descending, term.collation)) a.2 b.2).isLE) ∧
        L = ordered.map Prod.fst := by
  obtain ⟨certificate, valid, sorted, perm, pairwise, rfl⟩ :=
    Query.exists_sorted_of_meaningOn simple found permitted arranged
  exact ⟨certificate, valid, sorted, perm, pairwise, by simp [offset, limit, Bags.slice_none]⟩

/-- Window rule over the meaning: for each context, query that is not compound, query
{lit}`bound` that {name}`Query.bindWindow` gives for it, source rows, result that the meaning
permits and list {lit}`L` that the result permits: some certificate is valid for the rows, and
{lit}`L` has as many rows as the window of {lit}`bound` takes of the records of the evaluator
with that certificate ({name}`Query.uniqueRecords`):
- without {lit}`LIMIT`, the number of records after {lit}`OFFSET`, 0 when the offset is past the
  end;
- with {lit}`LIMIT` {lit}`limit`, the smaller of {lit}`limit` and that number.

Proof sketch: {lit}`L` is the window over a permutation of the records
({name}`Query.exists_sorted_of_meaningOn`), so count the rows after dropping the offset and taking the limit. -/
theorem Query.length_of_meaningOn {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} {L : List (List Value)}
    (simple : query.compound = none) (found : query.bindWindow context.parameters = some bound)
    (permitted : query.meaningOn context (Bag.ofList rows) result) (arranged : result.arrange L) :
    ∃ certificate : BlockCertificate, certificate.Valid context query rows ∧
      (bound.limit = none →
        L.length = (query.uniqueRecords context rows certificate).length - bound.offset) ∧
      ∀ limit, bound.limit = some limit → L.length =
        min limit ((query.uniqueRecords context rows certificate).length - bound.offset) := by
  obtain ⟨certificate, valid, sorted, perm, -, rfl⟩ :=
    Query.exists_sorted_of_meaningOn simple found permitted arranged
  refine ⟨certificate, valid, ?_⟩
  rw [List.length_map]
  refine ⟨fun none => ?_, fun limit some => ?_⟩
  · simp [none, Bags.slice_none, perm.length_eq]
  · simp [some, Bags.slice_some, perm.length_eq]

/-- Result rule over the meaning, without a window: for each context, query that is not
compound, query {lit}`bound` that {name}`Query.bindWindow` gives for it with {lit}`OFFSET` 0 and
no {lit}`LIMIT`, source rows, result that the meaning permits and list {lit}`L` that the result
permits: some certificate is valid for the rows, and {lit}`L` is a permutation of the rows of all
the records of the evaluator with that certificate ({name}`Query.uniqueRecords`). This holds for
every {lit}`ORDER BY`.
Proof sketch: without a window, {lit}`L` is the rows of a permutation of the records
({name}`Query.exists_sorted_of_meaningOn`). -/
theorem Query.perm_of_meaningOn {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} {L : List (List Value)}
    (simple : query.compound = none) (found : query.bindWindow context.parameters = some bound)
    (offset : bound.offset = 0) (limit : bound.limit = none)
    (permitted : query.meaningOn context (Bag.ofList rows) result) (arranged : result.arrange L) :
    ∃ certificate : BlockCertificate, certificate.Valid context query rows ∧
      L.Perm ((query.uniqueRecords context rows certificate).map Prod.fst) := by
  obtain ⟨certificate, valid, sorted, perm, -, rfl⟩ :=
    Query.exists_sorted_of_meaningOn simple found permitted arranged
  exact ⟨certificate, valid, by simpa [offset, limit, Bags.slice_none] using perm.map Prod.fst⟩

/-- Window order rule over the meaning: for each context, query that is not compound, query
{lit}`bound` that {name}`Query.bindWindow` gives for it with an {lit}`OFFSET` other than 0 or a
{lit}`LIMIT`, source rows, result that the meaning permits and list {lit}`L` that the result
permits: some certificate is valid for the rows, and {lit}`L` is the rows of a permutation of a
sublist of the records of the evaluator with that certificate ({name}`Query.uniqueRecords`), in
order by the {lit}`ORDER BY` terms. The premise on the window only routes the rule: without a
window, {name}`Query.exists_sorted_perm_of_meaningOn` gives all the records, which is more.
Proof sketch: the window of a sorted permutation is a sublist of it ({name}`slice_sublist`), and a
sublist of a permutation is a permutation of a sublist. -/
theorem Query.exists_sorted_of_meaningOn_window {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} {L : List (List Value)}
    (simple : query.compound = none) (found : query.bindWindow context.parameters = some bound)
    (_window : bound.offset ≠ 0 ∨ bound.limit ≠ none)
    (permitted : query.meaningOn context (Bag.ofList rows) result) (arranged : result.arrange L) :
    ∃ certificate : BlockCertificate, certificate.Valid context query rows ∧
      ∃ ordered : List Record, (∃ picked : List Record,
        picked.Sublist (query.uniqueRecords context rows certificate) ∧ ordered.Perm picked) ∧
        ordered.Pairwise (fun a b => (compareSort (query.orderBy.map fun term =>
          (term.descending, term.collation)) a.2 b.2).isLE) ∧
        L = ordered.map Prod.fst := by
  obtain ⟨certificate, valid, sorted, perm, pairwise, rfl⟩ :=
    Query.exists_sorted_of_meaningOn simple found permitted arranged
  obtain ⟨other, otherPerm, otherSublist⟩ :=
    List.exists_perm_sublist (slice_sublist bound.offset bound.limit sorted) perm
  exact ⟨certificate, valid, _, ⟨other, otherSublist, otherPerm.symm⟩,
    pairwise.sublist (slice_sublist _ _ _), rfl⟩

/-- Cardinality rule over the meaning: for each context, query that is not compound, query
{lit}`bound` that {name}`Query.bindWindow` gives for it, source rows and result that the meaning
permits: some certificate is valid for the rows, and the bag of all the rows of the result
({name}`Ranked.toBag`) has as many rows as the result rows of {lit}`bound` with that certificate
({name}`Query.results`).
Proof sketch: the block completeness law gives a valid certificate whose ranked run is the result
({name}`Query.exists_certificate_of_meaningOn`), and the result rows of {lit}`bound` with it are
an arrangement of its ranked result ({name}`Query.rankedResults_arrange`). -/
theorem Query.card_toBag_of_meaningOn {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} {result : Ranked (List Value)}
    (simple : query.compound = none) (found : query.bindWindow context.parameters = some bound)
    (permitted : query.meaningOn context (Bag.ofList rows) result) :
    ∃ certificate : BlockCertificate, certificate.Valid context query rows ∧
      result.toBag.card = (bound.results context rows certificate).length := by
  obtain ⟨certificate, valid, rfl⟩ := Query.exists_certificate_of_meaningOn simple permitted
  refine ⟨certificate, valid, ?_⟩
  rw [Query.rankedRun, found, Option.map_some, Option.getD_some]
  exact (Ranked.mem_toBag_of_arrange (bound.rankedResults_arrange context rows certificate) []).2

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
    have first : distinctRecords collations = Bag.firstOfEach
        (fun a b : Record => sameOutput collations a.1 b.1) := by
      funext rows
      rw [Bag.firstOfEach_eq]
      rfl
    rw [first] at member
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

end Resolved

end Belay.Sqlite.Model
