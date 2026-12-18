module

public import Belay.Sqlite.Model.Certificates.Exec
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.WindowMappingLaws
import Belay.Sqlite.Model.Bags.WindowResultsLaws
import Belay.Sqlite.Model.Certificates.DecisionLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExceptCombineLaws
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.MeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheckLaws
import all Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Query.Steps.WindowZeroLaws

public section

set_option doc.verso true

/-! A listable block enumerates exactly the canonical forms of its permitted rankings. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- For every query and list of source rows, a literal zero limit permits exactly the empty
ranking. Proof sketch: each window is empty. The default groups, DISTINCT order and rank
supply an input to that window. -/
theorem Query.blockMeaning_of_limit_zero (context : EvalContext) {query : Query}
    (rows : GroupRows) (zero : query.limit = some 0) :
    query.blockMeaning context (Bag.ofList rows) = pure [] := by
  unfold Query.blockMeaning
  rw [Bag.filter_ofList, zero]
  refine ND.ext fun out => ⟨?_, ?_⟩
  · rintro ⟨_, _, _, _, ranked, _, w, hw, rfl⟩
    rw [Ranked.window_zero] at hw
    cases hw
    change Ranked.map Prod.fst ([] : Ranked Record) = []
    rw [Ranked.map_groups, List.map_nil]
  · rintro rfl
    let kept := filtered context query rows
    let found := records context query kept
    let unique := match query.distinct with
      | some cols => distinctRecords cols found
      | none => found
    refine ⟨Bag.ofList found, Query.recordsMeaning_of_valid kept (c := {}) (by simp),
      Bag.ofList unique, (distinctMeaning_iff ..).mpr ⟨none, by simp, ?_⟩,
      (Ranked.rankLists query.recordOrder unique).map Bag.ofList, ?_, [], ?_, ?_⟩
    · rfl
    · rw [Ranked.rank_ofList _ query.recordOrder_total query.recordOrder_trans]
      rfl
    · rw [Ranked.window_zero]
      rfl
    · change [] = Ranked.map Prod.fst ([] : Ranked Record)
      rw [Ranked.map_groups, List.map_nil]

/-- If the record and DISTINCT checks both pass, the block permits exactly the visible
projection of the window over its default record groups. Proof sketch: each check fixes
the bag it tests. Ranking the default records then gives their ordered tie groups. -/
theorem Query.blockMeaning_of_certainRecords {context : EvalContext} {query : Query}
    {rows : GroupRows} (head : query.headCertain context rows = true)
    (distinct : query.distinctRecordsCertain context rows = true) :
    query.blockMeaning context (Bag.ofList rows) = Ranked.map Prod.fst <$>
      Ranked.window query.offset query.limit ((Ranked.rankLists query.recordOrder
        (query.defaultBlockRecords context rows)).map Bag.ofList) := by
  let kept := filtered context query rows
  let found := records context query kept
  have only : distinctMeaning query.distinct (Bag.ofList found) =
      pure (Bag.ofList (query.defaultBlockRecords context rows)) := by
    unfold Query.distinctRecordsCertain at distinct
    unfold Query.defaultBlockRecords
    cases hd : query.distinct with
    | none => rfl
    | some cols =>
      rw [hd] at distinct
      have cmp := (Certificates.classesSingle_iff (same := sameRecord cols)
        (fun r => sameOutput_self cols r.1) found).mp distinct
      have h := Bag.distinct_ofList (sameRecord cols) found fun x hx y hy =>
        ⟨cmp x hx y hy, fun eq => eq ▸ sameOutput_self cols x.1⟩
      rw [Bag.firstOfEach_eq] at h
      exact h
  unfold Query.blockMeaning
  rw [Bag.filter_ofList]
  change (query.recordsMeaning context (Bag.ofList kept) >>= _) = _
  rw [Query.recordsMeaning_of_certain (kept := kept) head, pure_bind]
  change (distinctMeaning query.distinct (Bag.ofList found) >>= _) = _
  rw [only, pure_bind]
  rw [Ranked.rank_ofList _ query.recordOrder_total query.recordOrder_trans, pure_bind]

/-- For every noncompound query with a literal limit, if the block is listable on its source
rows, its permitted rankings are exactly the windows over the default visible tie groups.
Proof sketch: zero limits give the empty result. Otherwise the records and DISTINCT are
certain. Ranking gives the default tie groups and projection commutes with their window. -/
theorem Query.blockMeaning_of_listable {context : EvalContext} {query : Query} {rows : GroupRows}
    (simple : query.compound = none) (literal : query.limitParameter = none)
    (listable : query.listableOn context rows = true) :
    query.blockMeaning context (Bag.ofList rows) = Ranked.window query.offset query.limit
      ((query.tieGroupRows context rows).map Bag.ofList) := by
  rw [Query.listableOn, Bool.or_eq_true, Query.windowEmpty_literal context literal,
    beq_iff_eq] at listable
  rcases listable with zero | listable
  · rw [Query.blockMeaning_of_limit_zero context rows zero, zero, Ranked.window_zero]
  obtain ⟨head, distinct⟩ := Bool.and_eq_true_iff.mp listable
  rw [Query.blockMeaning_of_certainRecords head distinct, Ranked.window_map]
  simp only [Query.tieGroupRows, Ranked.map_groups, Function.comp_def, Bag.map_ofList, List.map_map, Query.uniqueRecords, simple]
  rfl

/-- For each context, query, query {lit}`bound` that {name}`Query.bindWindow` gives for it with the
values of the context, and source rows: {lit}`bound` is listable on the rows exactly when the
query is. Proof sketch: the windows of both keep no row together
({name}`Query.windowEmpty_bound`), and {lit}`bound` is the query with other window fields
({name}`Query.bindWindow_some`), which the other tests do not read. -/
theorem Query.listableOn_bound {context : EvalContext} {query bound : Query}
    (found : query.bindWindow context.parameters = some bound) (rows : List (List Value)) :
    bound.listableOn context rows = query.listableOn context rows := by
  have empty := Query.windowEmpty_bound found
  obtain ⟨limit, offset, rfl⟩ := Query.bindWindow_some _ query bound found
  unfold Query.listableOn
  rw [empty]
  rfl

/-- The listing law over source rows (ADR 0035, D9): for each context, query that is not compound
and whose {lit}`LIMIT` is not a parameter, source rows on which the query is listable
({name}`Query.listableOn`), and ranked result {lit}`result`: {lit}`result` is in the list of the
results of the evaluator ({name}`Query.possibleResults`) exactly when the block relation
on the bag of the rows permits a result whose canonical form ({name}`Ranked.canon`) is
{lit}`result`. Proof sketch: the meaning is the window of the tie groups
({name}`Query.blockMeaning_of_listable`), and the list of the window results over these groups
permits exactly the results of that window ({name}`Ranked.mem_windowResults`). -/
theorem Query.mem_possibleResults_iff_blockMeaning {context : EvalContext} {query : Query}
    {rows : List (List Value)} (simple : query.compound = none)
    (literal : query.limitParameter = none) (listable : query.listableOn context rows = true)
    (result : Ranked (List Value)) :
    result ∈ query.possibleResults context rows ↔
      ∃ permitted, query.blockMeaning context (Bag.ofList rows) permitted ∧
        permitted.canon = result := by
  rw [Query.blockMeaning_of_listable simple literal listable, Query.possibleResults,
    List.mem_map]
  simp only [Ranked.mem_windowResults]

/-- The listing law with the window bound (ADR 0035, D9): for each context, query that is not
compound, query {lit}`bound` that {name}`Query.bindWindow` gives for it with the values of the
context, source rows on which the query is listable, and ranked result {lit}`result`:
{lit}`result` is in the list of the results of {lit}`bound` ({name}`Query.possibleResults`)
exactly when the meaning of the query on the bag of the rows ({name}`Query.meaningOn`) permits a
result whose canonical form is {lit}`result`.
Proof sketch: the meaning reads the block relation of {lit}`bound`, and {lit}`bound` is listable
({name}`Query.listableOn_bound`); then {name}`Query.mem_possibleResults_iff_blockMeaning`. -/
theorem Query.mem_possibleResults_iff_meaningOn {context : EvalContext} {query bound : Query}
    {rows : List (List Value)} (simple : query.compound = none)
    (found : query.bindWindow context.parameters = some bound)
    (listable : query.listableOn context rows = true) (result : Ranked (List Value)) :
    result ∈ bound.possibleResults context rows ↔
      ∃ permitted, query.meaningOn context (Bag.ofList rows) permitted ∧
        permitted.canon = result := by
  have literal : bound.limitParameter = none := by
    obtain ⟨limit, offset, rfl⟩ := Query.bindWindow_some _ query bound found
    rfl
  rw [Query.mem_possibleResults_iff_blockMeaning (Query.bound_simple found simple) literal
    ((Query.listableOn_bound found rows).trans listable)]
  simp only [Query.meaningOn, found, Option.some.injEq, exists_eq_left']

/-! The DISTINCT test compares whole records. The listing law relates source rows to the
permitted rankings over a database. -/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each collations and list of records {lit}`l`: the DISTINCT test of the records
({name}`Certificates.classesSingle` under {name}`sameRecord`) is true exactly when any two
records of {lit}`l` whose result rows compare equal ({name}`sameOutput`) are equal, with their
sort values. Proof sketch: {name}`Certificates.classesSingle_iff`, because each row compares
equal to itself ({name}`sameOutput_self`). -/
theorem classesSingle_sameRecord_iff (collations : List Collation) (l : List Record) :
    Certificates.classesSingle (sameRecord collations) l = true ↔
      ∀ a ∈ l, ∀ b ∈ l, sameRecord collations a b = true → a = b :=
  Certificates.classesSingle_iff (fun record => sameOutput_self collations record.1) l

/-- The listing law over a database (ADR 0035, D9): for each context, query that is not compound
and has no derived source, list of subqueries such that the query and each listed query
have no expression subquery, database, initial database, source rows {lit}`source` that
{name}`Query.source` gives, query {lit}`bound` that {name}`Query.bindWindow` gives with the values
of the context, and ranked result {lit}`result`, if the query is listable over the database
({name}`Query.listable`) and {name}`Query.readerRoot?` selects no root in that context,
{lit}`result` is in the list of the results of {lit}`bound` on the
source rows ({name}`Query.possibleResults`) exactly when the meaning of the query over the
database ({name}`Query.meaning`) permits a result whose canonical form is {lit}`result`.
Proof sketch: the meaning is the meaning on the bag of the source rows ({name}`Query.meaning_iff`),
and {name}`Query.mem_possibleResults_iff_meaningOn`. -/
theorem Query.mem_possibleResults_iff_meaning {context : EvalContext} {query bound : Query}
    {database : Database} {initial : Option Database} (simple : query.compound = none)
    {subs : List Query} (clean : (query :: subs).all Query.withoutExpressionSubqueries = true)
    (plain : query.sources.all (!·.source.isSubquery) = true) {source : SourceRows}
    (found : query.source context database initial = some source)
    (bound_found : query.bindWindow context.parameters = some bound)
    (listable : query.listable context database initial = true) (result : Ranked (List Value))
    (structural : query.readerRoot? subs context = none := by rfl) :
    result ∈ bound.possibleResults context source.rows ↔
      ∃ permitted, query.meaning context database initial subs permitted ∧
        permitted.canon = result := by
  rw [Query.listable, found] at listable
  rw [Query.mem_possibleResults_iff_meaningOn simple bound_found listable]
  simp only [Query.meaning_iff simple plain clean found _ structural]

/-! A sufficient certainty check for the result of a block. -/

/-- A block that passes its certainty check is listable over the same source rows.
Proof sketch: the first two checks are the record and DISTINCT checks for listing. -/
theorem Query.listableOn_of_blockCertain {context : EvalContext} {query : Query} {rows : GroupRows}
    (certain : query.blockCertain context rows = true) : query.listableOn context rows = true := by
  obtain ⟨head, distinct, _⟩ := Bool.and_eq_true_iff.mp certain |>.imp_right Bool.and_eq_true_iff.mp
  simp [Query.listableOn, head, distinct]

/-- If the block is certain on its source rows, its only permitted ranking is the projection
of the unswapped window over the default records. This also holds for the block fields of
a compound query. Proof sketch: the head and DISTINCT fix the record groups. The window
check makes every arrangement of each cut group give the same bag. -/
theorem Query.blockCertain_meaning {context : EvalContext} {query : Query} {rows : GroupRows}
    (certain : query.blockCertain context rows = true) :
    query.blockMeaning context (Bag.ofList rows) = pure (Ranked.map Prod.fst
      ((Ranked.windowLists query.offset query.limit (Ranked.rankLists query.recordOrder
        (query.defaultBlockRecords context rows))).map Bag.ofList)) := by
  obtain ⟨head, distinct, window⟩ :=
    Bool.and_eq_true_iff.mp certain |>.imp_right Bool.and_eq_true_iff.mp
  rw [Query.blockMeaning_of_certainRecords head distinct]
  rw [Certificates.window_of_certain _ _ _ window, map_pure]

/-!
# The check with a certificate for one query block over source rows

{lit}`Query.checkOn` decides for a query block over a list of source rows whether a certificate
shows a ranked result (ADR 0035, D7): the certificate is valid, the run with it does not fail, and
the canonical form of its ranked result is the canonical form of the given result. When the check
is true, the meaning of the block permits a result with the same canonical form
({lit}`Query.checkOn_sound`). When no valid certificate with that result fails, each permitted
result has a certificate that passes ({lit}`Query.checkOn_complete`). The check over a database,
the Level 1 check, is in {lit}`NestedCheck.lean`.

-/

/-- For all ranked results {lit}`first` and {lit}`second`: {name}`sameCanon` is true exactly when
their canonical forms are equal. Proof sketch: the Boolean equality of a decidable equality. -/
theorem sameCanon_iff {α : Type} [DecidableEq α] [DecidableEq (Bag α)] (first second : Ranked α) :
    sameCanon first second = true ↔ first.canon = second.canon := by
  simp [sameCanon]

/-- For each context, query, source rows, certificate and ranked result: the check over the rows is
true exactly when
- the certificate is valid for the rows ({name}`BlockCertificate.Valid`),
- the run with the certificate does not fail ({name}`QueryRun.failed`), and
- the canonical form of the ranked result of the run is the canonical form of {lit}`result`.

Proof sketch: by definition, with {name}`BlockCertificate.valid_iff` and {name}`sameCanon_iff`. -/
theorem Query.checkOn_iff (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) (result : Ranked (List Value)) :
    query.checkOn context rows certificate result = true ↔
      certificate.Valid context query rows ∧ (query.run context rows certificate).failed = false ∧
        (query.rankedRun context rows certificate).canon = result.canon := by
  simp only [Query.checkOn, Bool.and_eq_true, Bool.not_eq_true',
    BlockCertificate.valid_iff, sameCanon_iff, and_assoc]

/-- Soundness of the check over source rows: for each context, query that is not compound, source
rows, certificate and ranked result {lit}`result` on which the check is true: the meaning of the
bag of the rows permits a ranked result whose canonical form is the canonical form of
{lit}`result`. The proof reads from the failure only that the run is not a mismatch.
Proof sketch: the run is not a mismatch, so the window binds ({name}`Query.binds_of_run`), and
{name}`Query.meaningOn_rankedRun` permits the ranked result of the run. -/
theorem Query.checkOn_sound {context : EvalContext} {query : Query} {rows : List (List Value)}
    {certificate : BlockCertificate} {result : Ranked (List Value)} (simple : query.compound = none)
    (check : query.checkOn context rows certificate result = true) :
    ∃ permitted, query.meaningOn context (Bag.ofList rows) permitted ∧
      permitted.canon = result.canon := by
  obtain ⟨valid, notFailed, same⟩ := (Query.checkOn_iff ..).mp check
  simp only [QueryRun.failed, Bool.or_eq_false_iff] at notFailed
  exact ⟨_, Query.meaningOn_rankedRun simple
    (Query.binds_of_run context rows certificate simple notFailed.2) valid, same⟩

/-- Completeness of the check over source rows: for each context, query that is not compound,
source rows and ranked result such that
- the meaning of the bag of the rows permits the result, and
- no valid certificate whose ranked result ({name}`Query.rankedRun`) is equal to the result fails:

some certificate passes the check of the result. A valid certificate with another ranked result
can fail.
Proof sketch: {name}`Query.exists_certificate_of_meaningOn` gives a valid certificate with this
ranked result, and the premise excludes its failure. -/
theorem Query.checkOn_complete {context : EvalContext} {query : Query} {rows : List (List Value)}
    {result : Ranked (List Value)} (simple : query.compound = none)
    (permitted : query.meaningOn context (Bag.ofList rows) result)
    (noFailure : ∀ certificate, certificate.Valid context query rows →
      query.rankedRun context rows certificate = result →
      (query.run context rows certificate).failed = false) :
    ∃ certificate, query.checkOn context rows certificate result = true := by
  obtain ⟨certificate, valid, same⟩ := Query.exists_certificate_of_meaningOn simple permitted
  exact ⟨certificate, (Query.checkOn_iff ..).mpr ⟨valid, noFailure _ valid same, by rw [same]⟩⟩

/-- For each context, query that is not compound, source rows, ranked result {lit}`result`, limit,
list of candidate certificates and certificate {lit}`c`: if the bounded search with the check over
the rows ({name}`search` with {name}`Query.checkOn`) finds {lit}`c`, then the meaning of
the bag of the rows permits a ranked result whose canonical form is the canonical form of
{lit}`result`. The theorem holds for each list of candidates, so also for the proposals of each
finder, with errors or not.
Proof sketch: the found certificate passes the check ({name}`search_found`), and
{name}`Query.checkOn_sound`. -/
theorem Query.searchWithOn_found {context : EvalContext} {query : Query}
    {rows : List (List Value)} {result : Ranked (List Value)} {limit : Nat}
    {candidates : List BlockCertificate} {c : BlockCertificate} (simple : query.compound = none)
    (found : search (fun c => query.checkOn context rows c result) limit candidates = .found c) :
    ∃ permitted, query.meaningOn context (Bag.ofList rows) permitted ∧
      permitted.canon = result.canon :=
  Query.checkOn_sound simple (search_found _ limit candidates found).2

end Belay.Sqlite.Model.Resolved
