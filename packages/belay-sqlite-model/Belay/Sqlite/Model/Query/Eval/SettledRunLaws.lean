module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.ExceptCombineLaws
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.SettledRun
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Eval.SettledRun

public section

set_option doc.verso true

/-!
# Laws of the run for the readers that refuse an uncertain DISTINCT

The settled run ({name}`Belay.Sqlite.Model.Resolved.Query.settledRun`) is the run when the
DISTINCT is settled, it keeps the overflow and the mismatch of the run, and for a query that is
not compound its fault depends on the certainty test of its reader. The definitions are in
{lit}`SettledRun.lean`, which has no theorems, so a run reads them without these proofs.
-/

namespace Belay.Sqlite.Model.Resolved

/-- For each context, query that is not compound, source rows, query {lit}`bound` that the
window binds to with the values of the context and choice {lit}`readsOrder`: the DISTINCT is
settled ({name}`Query.distinctSettled`) exactly when the test of the evaluator on {lit}`bound`
holds: {name}`Query.distinctRecordsCertain` with {lit}`readsOrder` (the default), else
{name}`Query.distinctRowsCertain`. Proof sketch: unfold {name}`Query.distinctSettled` and rewrite
with the two premises; the test of {lit}`bound` stays. -/
theorem Query.distinctSettled_single {context : EvalContext} {query bound : Query}
    (rows : List (List Value)) (single : query.compound = none)
    (window : query.bindWindow context.parameters = some bound) (readsOrder : Bool := true) :
    query.distinctSettled context rows readsOrder =
      if readsOrder then bound.distinctRecordsCertain context rows
      else bound.distinctRowsCertain context rows := by
  simp [Query.distinctSettled, single, window]

/-- For each context, query, source rows, choice {lit}`readsOrder` and certificate: when the
DISTINCT is settled for the choice ({name}`Query.distinctSettled`), the settled run with the
choice is the run ({name}`Query.run`). Proof sketch: a settled DISTINCT makes
{name}`Query.refusesDistinct` false, so {name}`Query.settledRun` keeps the run. -/
theorem Query.settledRun_of_settled {context : EvalContext} {query : Query}
    {rows : List (List Value)} {readsOrder : Bool}
    (settled : query.distinctSettled context rows readsOrder = true)
    (certificate : BlockCertificate := {}) :
    query.settledRun context rows certificate readsOrder = query.run context rows certificate := by
  simp [Query.settledRun, Query.refusesDistinct, settled]

/-- For each context, query that is not compound, source rows, certificate, query {lit}`bound`
that the window binds to with the values of the context and choice {lit}`readsOrder`: the settled
run is the result rows of {lit}`bound`; the fault {lean}`Fault.must` when {lit}`bound` certainly
fails ({name}`Query.mustFail`), else {lean}`Fault.may` when it possibly fails
({name}`Query.mayFail`) or its DISTINCT is uncertain ({name}`Query.distinctRecordsCertain` with
{lit}`readsOrder`, the default, else {name}`Query.distinctRowsCertain`), else {lean}`Fault.none`;
the overflow of {name}`Query.fails`; and no mismatch. Proof sketch:
rewrite the run with {lit}`bound` ({name}`Query.distinctSettled`), then split on the certain
failure, the possible failure and the DISTINCT test. -/
theorem Query.settledRun_single (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate := {}) {bound : Query}
    (single : query.compound = none) (window : query.bindWindow context.parameters = some bound)
    (readsOrder : Bool := true) :
    query.settledRun context rows certificate readsOrder =
      { rows := bound.results context rows certificate,
        fault := if bound.mustFail context rows then .must
          else if bound.mayFail context rows || !(if readsOrder then
            bound.distinctRecordsCertain context rows else bound.distinctRowsCertain context rows)
          then .may
          else .none,
        overflow := bound.fails context rows certificate, mismatch := false } := by
  simp only [Query.settledRun, Query.refusesDistinct, Query.run, Query.distinctSettled, single,
    window]
  cases readsOrder <;> cases bound.mustFail context rows <;> cases bound.mayFail context rows <;>
    cases bound.distinctRecordsCertain context rows <;>
    cases bound.distinctRowsCertain context rows <;> simp

/-- Compound queries handle duplicates in the compound operator. Proof sketch: select
the compound branch of the distinct check. -/
theorem Query.distinctSettled_compound {q : Query} {compound : Compound}
    (shape : q.compound = some compound) (context : EvalContext) (rows : List (List Value)) (reads : Bool) :
    q.distinctSettled context rows reads = true := by simp [Query.distinctSettled, shape]

/-- An invalid window needs no duplicate decision. Proof sketch: select the failed window branch. -/
theorem Query.distinctSettled_invalid_window {q : Query} {context : EvalContext}
    (single : q.compound = none) (window : q.bindWindow context.parameters = none)
    (rows : List (List Value)) (reads : Bool) : q.distinctSettled context rows reads = true := by
  simp [Query.distinctSettled, single, window]

end Belay.Sqlite.Model.Resolved
