module

import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import Belay.Sqlite.Model.Query.Steps.RankedRun
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryRun

public section

set_option doc.verso true

/-! Check a proposed block certificate against the expected ranked result. -/

namespace Belay.Sqlite.Model.Resolved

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

end Belay.Sqlite.Model.Resolved
