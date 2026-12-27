module

public import Belay.Sqlite.Model.Mutation.Writes.RecordTransfer
public import Belay.Sqlite.Model.Query
import all Belay.Sqlite.Model.Mutation.Writes.RecordTransfer
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! Agreement on source tables preserves record transfer eligibility and
results, so changing unrelated rows cannot change the bulk copy path. -/

namespace Belay.Sqlite.Model

/-- For any query whose sources agree in two current frames with no
initial images, {name}`Resolved.Query.emptyScan` gives the same answer in
both. Disagreeing sources impose no condition. Proof sketch: only a
single base table can pass the test. Its lookup is identical. -/
theorem Resolved.Query.emptyScan_agrees (q : Resolved.Query) {a b : Database}
    (own : q.Agrees a b none none) : q.emptyScan a = q.emptyScan b := by
  unfold emptyScan
  split
  · rename_i _ src
    rw [q.single_table_agrees own src]
  · rfl

/-- For every target, source cell list, query, conflict algorithm,
optional rules and common target table, assume the target databases
have equal catalogs and the scan frames have equal catalogs and agree
on the query sources. Then {name}`recordTransfer` returns the identical
decision, including any copied rows or unknown result. There is no
claim if a premise fails.

Proof sketch: the empty-scan check agrees. Only a single-table query
can reach the transfer checks. Its table, the supplied target table,
both catalogs and the rules are the same in both runs. -/
theorem recordTransfer_agrees (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (algorithm : Option ConflictAlgorithm) (rules : Option Resolved.WriteRules) (table : Table)
    {db db' a b : Database} (targetCat : db.catalog = db'.catalog)
    (sourceCat : a.catalog = b.catalog) (own : q.Agrees a b none none) :
    recordTransfer target cells q algorithm rules db a table =
      recordTransfer target cells q algorithm rules db' b table := by
  simp only [recordTransfer, q.emptyScan_agrees own, sourceCat, targetCat, Id.run]
  split
  · rfl
  · split
    · rename_i _ _ _ src
      rw [q.single_table_agrees own src]
    · rfl

/-- For any transfer decision, query, context and streaming flag,
equal frame catalogs and source agreement give identical
{name}`RecordTransfer.productions`, including failure. There is no
claim otherwise. Proof sketch: ordinary production uses
{name}`Resolved.Query.productions_agrees`. A copy or unknown decision
already determines the result. -/
theorem RecordTransfer.productions_agrees (plan : RecordTransfer) (q : Resolved.Query)
    (ctx : Resolved.EvalContext) (streaming : Bool) {a b : Database}
    (catalog : a.catalog = b.catalog) (own : q.Agrees a b none none) :
    plan.productions q ctx a streaming = plan.productions q ctx b streaming := by
  cases plan <;> simp only [productions, q.productions_agrees ctx streaming catalog own]

end Belay.Sqlite.Model
