module

import Belay.Sqlite.Model.Certificates.Certainty
import Belay.Sqlite.Model.Query.Eval.PossibleResults
import Belay.Sqlite.Model.Query.Eval.QueryEval
import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Steps.GroupCertain

public section

set_option doc.verso true

/-! Default records and the certainty check for a query block. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- The records that a block ranks with default group choices and DISTINCT representatives.
Use the block's own records here, including when a compound query contains this block. -/
def Query.defaultBlockRecords (context : EvalContext) (query : Query) (rows : GroupRows) :
    List Record :=
  let found := records context query (filtered context query rows)
  match query.distinct with
  | some cols => distinctRecords cols found
  | none => found

/-- Whether the records and DISTINCT representatives are certain and the window cuts only
groups of equal records. For example, a window that keeps all rows preserves a full tie. -/
def Query.blockCertain (context : EvalContext) (query : Query) (rows : GroupRows) : Bool :=
  query.headCertain context rows && (query.distinctRecordsCertain context rows &&
    Certificates.windowCertain query.offset query.limit (Ranked.rankLists query.recordOrder
      (query.defaultBlockRecords context rows)))

end Belay.Sqlite.Model.Resolved
