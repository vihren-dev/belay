import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import Belay.Sqlite.Model.Certificates.CertaintyLaws
import Belay.Sqlite.Model.Query.Steps.BlockListingLaws

set_option doc.verso true

/-! A sufficient certainty check for the result of a block. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- Whether the records and DISTINCT representatives are certain and the window cuts only
groups of equal records. For example, a window that keeps all rows preserves a full tie. -/
def Query.blockCertain (context : EvalContext) (query : Query) (rows : GroupRows) : Bool :=
  query.headCertain context rows && (query.distinctRecordsCertain context rows &&
    Certificates.windowCertain query.offset query.limit (Ranked.rankLists query.recordOrder
      (query.defaultBlockRecords context rows)))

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
