module

import Belay.Sqlite.Model.Bags.ChoiceLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Eval.SelectWindowOrderRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SelectWindowRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.MeaningOrderLaws
import all Belay.Sqlite.Model.Query.Steps.RankedRun
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.RankedRun

public section

set_option doc.verso true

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

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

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

end Belay.Sqlite.Model.Resolved
