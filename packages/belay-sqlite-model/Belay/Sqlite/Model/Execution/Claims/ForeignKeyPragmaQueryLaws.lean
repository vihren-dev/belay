module

public import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStepOutput
import all Belay.Sqlite.Model.Execution.Claims.CounterexampleOutputResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ForeignKeyPragmaQueryLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectCalmRuleLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Foreign-key pragma row generation connected to the query statement that executes it.
Preparation remains a separate condition; empty generated rows do not establish compatible
parent schemas. -/

namespace Belay.Sqlite.Model

/-- For every connection, table choice, statement index and values, the prepared foreign-key
pragma returns exactly one empty row result if and only if its generated rows are empty.
An error or model restriction never satisfies either side. Proof sketch: the no-row law above,
then the canonical query output collapses empty alternatives to one empty result. -/
theorem resolvedStepOutput_keyCheck_empty (index : Nat) (connection : Connection)
    (parameters : List Value) (table : Option Nat) :
    resolvedStepOutput none index connection parameters (keyCheckQuery table) = .rows [] ↔
      (Resolved.PragmaRows.foreignKeyCheck table).rowsOn connection.state.database = some [] := by
  have emptyBag : Output.bag [] = .rows [] := by
    unfold Output.bag
    rw [(Bags.Ranked.canon_eq_nil_iff _).mpr (by rw [Bags.Ranked.toBag_oneGroup, Bags.Bag.card_ofList]; rfl)]
  constructor
  · intro empty
    apply (resolvedStepOutput_keyCheck_hasNoRows
        (permits := fun _ => False) index connection parameters table).mp
    rw [empty, ← emptyBag, Output.hasNoRows_bag]
    rfl
  · intro generated
    rw [resolvedStepOutput_keyCheck_bag index connection parameters table [] generated, List.map_nil, emptyBag]

end Belay.Sqlite.Model
