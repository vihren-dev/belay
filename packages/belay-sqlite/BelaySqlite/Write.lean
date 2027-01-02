import BelaySqlite.Read
import BelaySqlite.WriteInsert
import BelaySqlite.WriteRows

set_option doc.verso true

/-! The single-connection implementation of reads, schema edits and writes. -/

namespace BelaySqlite.Write
open Belay.Sqlite.Model

/-- Pass this evaluator to {name}`BelaySqlite.step` for programs that
mix SELECT with schema edits and writes. The enclosing driver handles
bindings, controls, counters, clocks and publication. A SELECT uses
{name}`Read.evaluate` on the same connection. -/
def evaluate : Evaluate := fun f =>
  let stmt := f.handle.bound
  let key : Decision := ⟨0, f.index, 0, 0, 0, 0⟩
  let db := f.connection.database
  let counters := f.connection.counters.view stmt.counterReads
  match stmt with
  | .query .. => Read.evaluate f
  | .insertSelect target cells q clauses returning algorithm subs rules =>
    insertQuery key f.now counters f.values db target cells q clauses returning algorithm subs rules
  | .begin | .commit | .rollback | .setting .. | .prepareError .. => unsupported f
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger ..
  | .addColumn .. | .drop .. | .rewrite .. | .dropColumn ..
  | .insert .. | .update .. | .upsert .. | .delete .. =>
    emit key (localChange f.now counters f.values db stmt)

end BelaySqlite.Write
