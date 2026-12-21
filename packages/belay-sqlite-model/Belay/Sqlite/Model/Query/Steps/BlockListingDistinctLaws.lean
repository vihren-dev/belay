module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.ExceptCombineLaws
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockListable
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.MeaningAggregateRulesLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLeafLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Certificates.Certainty
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.BlockListable
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.SourceKind

public section

set_option doc.verso true

/-! The DISTINCT test compares whole records. The listing law relates source rows to the
permitted rankings over a database. -/

namespace Belay.Sqlite.Model.Resolved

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

end Belay.Sqlite.Model.Resolved
