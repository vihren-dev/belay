module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.QueryWindow

public section

set_option doc.verso true

/-! Running a single query block after binding its window. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- Run rule: for every context, query that is no compound, rows and query {lit}`bound` that the
window binds to with the values of the context ({name}`Query.bindWindow`), the run of the query
({name}`Query.run`) is: the result rows of {lit}`bound`; the fault {lean}`Fault.must` when
{lit}`bound` certainly fails ({name}`Query.mustFail`), else {lean}`Fault.may` when it possibly
fails ({name}`Query.mayFail`), else {lean}`Fault.none`; the overflow of {name}`Query.fails`; and
no mismatch. Proof sketch: the definition of {name}`Query.run`. -/
theorem Query.run_single (context : EvalContext) (query : Query) (rows : List (List Value)) {bound : Query}
    (single : query.compound = none) (window : query.bindWindow context.parameters = some bound) :
    query.run context rows =
      { rows := bound.results context rows,
        fault := if bound.mustFail context rows then .must
          else if bound.mayFail context rows then .may else .none,
        overflow := bound.fails context rows, mismatch := false } := by
  simp [Query.run, single, window]

/-- For every context, query that is no compound, rows and query {lit}`bound` that the window
binds to: the run has no mismatch, no overflow and no fault exactly when {lit}`bound` has no
failing aggregate ({name}`Query.fails`), does not certainly fail ({name}`Query.mustFail`),
and does not possibly fail ({name}`Query.mayFail`). A {lit}`DISTINCT` whose kept records depend
on the plan gives no fault. Proof sketch: {name}`Query.run_single` and a case split on the two
Booleans of the fault. -/
theorem Query.run_clean_iff (context : EvalContext) (query : Query) (rows : List (List Value)) {bound : Query}
    (single : query.compound = none) (window : query.bindWindow context.parameters = some bound) :
    ((query.run context rows).mismatch = false ∧ (query.run context rows).overflow = false ∧
        (query.run context rows).fault = .none) ↔
      bound.fails context rows = false ∧ bound.mustFail context rows = false ∧
        bound.mayFail context rows = false := by
  rw [Query.run_single context query rows single window]
  cases bound.mustFail context rows <;> cases bound.mayFail context rows <;> simp

end Resolved

/-- An invalid window gives a mismatch before any rows are produced.
Proof sketch: the single-query branch returns the mismatch record. -/
theorem Resolved.Query.run_invalid_window (context : Resolved.EvalContext) (query : Resolved.Query)
    (rows : List (List Value)) (single : query.compound = none) (window : query.bindWindow context.parameters = none) :
    query.run context rows = { rows := [], fault := .none, overflow := false, mismatch := true } := by
  simp [Resolved.Query.run, single, window]

end Belay.Sqlite.Model
