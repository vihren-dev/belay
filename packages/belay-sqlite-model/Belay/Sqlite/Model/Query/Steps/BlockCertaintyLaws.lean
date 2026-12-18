module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockListable
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.BlockListable
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.GroupCertain

public section

set_option doc.verso true

/-! A sufficient certainty check for the result of a block. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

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

end Belay.Sqlite.Model.Resolved
