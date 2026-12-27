module

public import Belay.Sqlite.Model.Query.Steps.DependencyLaws
public import Belay.Sqlite.Model.Query.Eval.Production
import all Belay.Sqlite.Model.Query.Eval.Production
import all Belay.Sqlite.Model.Query.Steps.SourceOccurrenceAgreementLaws

public section

set_option doc.verso true

/-! Source agreement preserves query production for INSERT SELECT.
This lets a write reuse its input orders across unrelated row changes. -/

namespace Belay.Sqlite.Model.Resolved

/-- If two frames agree on the sources of a query without initial
images, and its sole source is a table, the two table lookups agree.
Both may be missing. Other source lists or failed agreement impose no
condition. Proof sketch: specialize {name}`Query.Agrees` to that source. -/
theorem Query.single_table_agrees (q : Query) {a b : Database}
    (own : q.Agrees a b none none) {mode pos cond}
    (src : q.sources = [⟨mode, .table pos, cond⟩]) : a.table pos = b.table pos :=
  own ⟨mode, .table pos, cond⟩ (by simp [src])

/-- For every query, context, streaming flag and two current databases
with equal catalogs and agreeing query sources, {name}`Query.productionAttempts`
returns the same list of attempts or the same failure. This includes
incomplete lists. There is no claim without both premises.

Proof sketch: replace the source using {name}`Query.source_agrees`.
The special single-table path uses the same table and catalog to
enumerate access orders. Other paths depend only on the common source. -/
theorem Query.productionAttempts_agrees (q : Query) (ctx : EvalContext) (streaming : Bool)
    {a b : Database} (catalog : a.catalog = b.catalog) (own : q.Agrees a b none none) :
    q.productionAttempts ctx a streaming = q.productionAttempts ctx b streaming := by
  simp only [productionAttempts, q.source_agrees ctx _ _ _ _ own, catalog]
  congr 1
  funext source
  split
  · rfl
  · split
    · rename_i _ _ _ src _
      rw [q.single_table_agrees own src]
    · rfl

/-- For every query, context and streaming flag, two current databases
with equal catalogs and agreeing query sources give identical
{name}`Query.productions`, including failure. Missing premises give
no conclusion. Proof sketch: substitute the common attempt list from
{name}`Query.productionAttempts_agrees` before sequencing and deduplication. -/
theorem Query.productions_agrees (q : Query) (ctx : EvalContext) (streaming : Bool)
    {a b : Database} (catalog : a.catalog = b.catalog) (own : q.Agrees a b none none) :
    q.productions ctx a streaming = q.productions ctx b streaming := by
  simp only [productions, q.productionAttempts_agrees ctx streaming catalog own]

end Belay.Sqlite.Model.Resolved
