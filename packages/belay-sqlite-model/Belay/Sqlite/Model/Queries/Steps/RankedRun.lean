import Belay.Sqlite.Model.Queries.Evaluation.PossibleResults
import Belay.Sqlite.Model.Queries.Evaluation.QueryRun
import Belay.Sqlite.Model.Bags.ArrangeGroups
import Belay.Sqlite.Model.Bags.WindowLists
import Belay.Sqlite.Model.Schema.Dispatch.QueryFunctions

set_option doc.verso true

/-!
# The ranked result of the run of a query block

The run of a query block with a certificate gives a ranked result: its tie groups after the
window, each group as a bag ({lit}`Query.rankedResults`). {lit}`Query.rankedRun` binds the window
as {lit}`Query.run` binds it, and {lit}`Query.rankedRunIn` reads the source rows of a database.
These are plain functions with no law. The laws of ADR 0035, D1 are in {lit}`BlockMeaning.lean`
and {lit}`BlockLaws.lean`.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- The ranked result that the evaluator gives with a certificate: the tie groups of the records
of the sort ({name}`Query.uniqueRecords`) in the stable order of {name}`Query.recordOrder`
({name}`Ranked.rankLists`), each arranged by the {lit}`ties` field
({name}`Ranked.arrangeGroups`), the window of {lit}`OFFSET` and {lit}`LIMIT` over the groups
({name}`Ranked.windowLists`), and the result row of each record, each group as a bag. Without a
choice, use {lean}`({} : BlockCertificate)`. -/
def Query.rankedResults (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) : Ranked (List Value) :=
  (Ranked.windowLists query.offset query.limit (Ranked.arrangeGroups certificate.ties
    (Ranked.rankLists query.recordOrder (query.uniqueRecords context rows certificate)))).map
    fun group => Bag.ofList (group.map Prod.fst)

/-- The ranked result of the run of a query with a certificate, as {name}`Query.run` binds the
window: the ranked result of the bound query ({name}`Query.rankedResults`), or no group for a
mismatch. -/
def Query.rankedRun (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) : Ranked (List Value) :=
  ((query.bindWindow context.parameters).map (·.rankedResults context rows certificate)).getD []

/-- The ranked result of a query over a database with a certificate: the ranked result of the run
on the source rows ({name}`Query.rankedRun`), or no group when {name}`Query.source` gives
{lean}`(none : Option SourceRows)`. Source rows with zero rows are run, so an aggregate query can
give a group there, for example the count 0. The
theorems read it only for a certificate that does not fail. -/
def Query.rankedRunIn (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (certificate : BlockCertificate) : Ranked (List Value) :=
  ((query.source context database initial).map (query.rankedRun context ·.rows certificate)).getD []

end Belay.Sqlite.Model.Resolved
