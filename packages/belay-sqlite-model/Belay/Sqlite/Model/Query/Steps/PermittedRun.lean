module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Calm.QueryReadiness
import Belay.Sqlite.Model.Query.Eval.NestedDispatch
import Belay.Sqlite.Model.Query.Eval.PossibleSources
import Belay.Sqlite.Model.Query.Eval.QueryOperations
import Belay.Sqlite.Model.Query.Steps.BlockCertainty

public section

set_option doc.verso true

/-!
# The ranked result of the run of a query block

The run of a query block with a certificate gives a ranked result: its tie groups after the
window, each group as a bag ({lit}`Query.rankedResults`). {lit}`Query.rankedRun` binds the window
as {lit}`Query.run` binds it. The block laws on source rows are in {lit}`BlockMeaningLaws.lean`.
-/

namespace Belay.Sqlite.Model

namespace Resolved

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

end Resolved

/-! Sample results for SELECT statements with more than one permitted ranking. -/

open Belay.Sqlite.Model.Bags

/-- The sample ranking of a statement with a permitted output.
For a linked result without a listing, use the canonical groups of the nested sample.
For a block, use {name}`Resolved.Query.rankedRun` with the default certificate when
{name}`Resolved.Query.coveredWith` covers the statement, readiness gives
{name}`Resolved.Readiness.noneFails`, and {name}`Resolved.Query.listable` is false.
Other statements give {lean}`(none : Option (Ranked (List Value)))`.
For example, the sample for {lit}`SELECT group_concat(c) FROM t` uses scan order.
Omit the initial database for a single-state query. -/
def Resolved.Query.permittedOn (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database := none) : Option (Ranked (List Value)) :=
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  let ran := query.runOn clock counters parameters database subqueries initial
  match query.nestedAnswer subqueries context database initial ran with
  | some (.rows sample none) => some (Ranked.canon (sample.groups.map Bag.ofList))
  | some .refused | some .overflow | some .mismatch | some .function
  | some (.rows _ (some _)) => none
  | none =>
    if query.coveredWith subqueries && query.readiness context database initial == .noneFails &&
        !query.listable context database initial then
      (query.source context database initial).map fun src =>
        (query.rankedRun context src.rows {}).canon
    else none

/-! Check a proposed block certificate against the expected ranked result. -/

namespace Resolved

open Belay.Sqlite.Model.Bags

/-- Whether two ranked results have the same canonical form ({name}`Ranked.canon`). Two ranked
results permit the same lists exactly then. -/
def sameCanon {α : Type} [DecidableEq α] [DecidableEq (Bag α)] (first second : Ranked α) : Bool :=
  first.canon == second.canon

/-- Whether a run of a query fails: its fault is not {lean}`Fault.none`, it overflows, or it is a
mismatch. -/
def QueryRun.failed (run : QueryRun) : Bool :=
  run.fault != .none || run.overflow || run.mismatch

/-- The check with a certificate over source rows. It accepts a valid certificate when the run
succeeds and its ranked result has the canonical form of {lit}`result`. -/
def Query.checkOn (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) (result : Ranked (List Value)) : Bool :=
  certificate.valid context query rows && !(query.run context rows certificate).failed &&
    sameCanon (query.rankedRun context rows certificate) result

end Resolved

end Belay.Sqlite.Model
