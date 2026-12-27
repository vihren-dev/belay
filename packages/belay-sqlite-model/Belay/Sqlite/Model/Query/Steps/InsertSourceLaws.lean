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

/-- For a fixed query, nested queries, parameters and two scan frames,
require agreement of nested reads, equality of a sole plain source
table when present and identical production attempts for every clock,
counter state and streaming mode in the context supplied by the second frame {name}`a`. This allows
a rowid probe to vary rows outside its key while preserving every input
the write consumes. -/
structure Query.InsertReads (q : Query) (subs : List Query) (params : List Value)
    (b a : Database) : Prop where
  /-- Every query in {name}`subs` satisfies {name}`Query.Agrees` between the two frames with both initial images absent. An empty list imposes no condition. -/
  nested : ∀ sub ∈ subs, sub.Agrees b a none none
  /-- For any mode, position and condition, if the sole source is an ordinary table, {name}`Database.table` at that position agrees in both frames. Other source lists impose no condition. -/
  table : ∀ {mode pos cond}, q.sources = [⟨mode, .table pos, cond⟩] → b.table pos = a.table pos
  /-- For every clock, counter state and streaming flag, {name}`Query.productionAttempts` agrees in both frames using the same {name}`statementContext` built from {name}`a`, even when production is incomplete. -/
  attempts : ∀ clock counts streaming,
    q.productionAttempts (statementContext clock counts params a subs) b streaming =
      q.productionAttempts (statementContext clock counts params a subs) a streaming

/-- For any query, nested queries, parameters and two scan frames with
equal catalogs, agreement on all resolved dependencies implies
{name}`Query.InsertReads`. No claim follows for failed premises.
Proof sketch: split dependencies into query and nested reads. Apply the
table and production agreement laws to the first part. -/
theorem Query.InsertReads.of_dependencies {q : Query} {subs : List Query} {params : List Value}
    {b a : Database} (catalog : b.catalog = a.catalog)
    (reads : ∀ r ∈ q.dependencies subs, r.Agrees b a none none) : q.InsertReads subs params b a := by
  obtain ⟨own, nested⟩ := (q.dependencies_iff ..).mp reads
  exact ⟨nested, fun src => q.single_table_agrees own src,
    fun _ _ _ => q.productionAttempts_agrees _ _ catalog own⟩

/-- For any frames satisfying {name}`Query.InsertReads`, every clock,
counter state and streaming mode gives equal {name}`Query.productions`
in the original context, including failure. Proof sketch: sequencing
and removing duplicates act on identical attempt lists. -/
theorem Query.InsertReads.productions {q : Query} {subs : List Query} {params : List Value}
    {b a : Database} (reads : q.InsertReads subs params b a) (clock counts streaming) :
    q.productions (statementContext clock counts params a subs) b streaming =
      q.productions (statementContext clock counts params a subs) a streaming := by
  simp only [Query.productions, reads.attempts]

end Belay.Sqlite.Model.Resolved
