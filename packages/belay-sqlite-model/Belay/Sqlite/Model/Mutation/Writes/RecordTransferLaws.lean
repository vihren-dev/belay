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

/-- For any query, parameters, nested queries and frames satisfying
{name}`Resolved.Query.InsertReads`, {name}`Resolved.Query.emptyScan` gives the same answer in
both. Failed premises give no guarantee. Proof sketch: only a
single base table can pass the test. Its lookup is identical. -/
theorem Resolved.Query.emptyScan_agrees (q : Resolved.Query) {a b : Database}
    {subs params} (own : q.InsertReads subs params a b) : q.emptyScan a = q.emptyScan b := by
  unfold emptyScan
  split
  · rename_i _ src
    rw [own.table src]
  · rfl

/-- For every target, source cell list, query, conflict algorithm,
optional rules and common target table, assume the target databases
have equal catalogs and the scan frames have equal catalogs and agree
according to {name}`Resolved.Query.InsertReads` for any given parameters
and nested queries. Then {name}`recordTransfer` returns the identical
decision, including any copied rows or unknown result. There is no
claim if a premise fails.

Proof sketch: the empty-scan check agrees. Only a single-table query
can reach the transfer checks. Its table, the supplied target table,
both catalogs and the rules are the same in both runs. -/
theorem recordTransfer_agrees (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (algorithm : Option ConflictAlgorithm) (rules : Option Resolved.WriteRules) (table : Table)
    {db db' a b : Database} (targetCat : db.catalog = db'.catalog)
    (sourceCat : a.catalog = b.catalog) {subs params} (own : q.InsertReads subs params a b) :
    recordTransfer target cells q algorithm rules db a table =
      recordTransfer target cells q algorithm rules db' b table := by
  simp only [recordTransfer, q.emptyScan_agrees own, sourceCat, targetCat, Id.run]
  split
  · rfl
  · split
    · rename_i _ _ _ src
      rw [own.table src]
    · rfl

/-- For any transfer decision, query, parameters, nested queries,
clock, counters and streaming flag, {name}`Resolved.Query.InsertReads`
gives identical {name}`RecordTransfer.productions` in the original
context, including failure. Proof sketch: ordinary production uses
{name}`Resolved.Query.InsertReads.productions`. Other decisions carry
their results directly. -/
theorem RecordTransfer.productions_agrees (plan : RecordTransfer) (q : Resolved.Query)
    {a b : Database} {subs params} (reads : q.InsertReads subs params b a)
    (clock counts streaming) :
    plan.productions q (Resolved.statementContext clock counts params a subs) b streaming =
      plan.productions q (Resolved.statementContext clock counts params a subs) a streaming := by
  cases plan <;> simp only [productions, reads.productions]

end Belay.Sqlite.Model
