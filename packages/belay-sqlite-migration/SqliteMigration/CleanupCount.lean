import BelaySqlite
import Belay.Sqlite.Program.Interaction

set_option doc.verso true

/-! Prove the exact reference interaction for a global COUNT over a NULL test.
The reference reads the canonical scan. The new operator counts stored rows. -/

namespace SqliteMigration.CleanupCount
open Belay.Core Belay.Sqlite Belay.Sqlite.Interaction Belay.Sqlite.Model
open Belay.Sqlite.Model.Resolved (Query EvalContext SourceRows sourceRows statementContext)
open BelaySqlite.Cleanup (selected query predicate predicate_truth predicate_clean)

/-- Neither polarity can produce a window mismatch, overflow or function
fault on any input in any context. Proof sketch: specialize the reference
checks to a global COUNT. The NULL test on a column cannot fail. -/
private theorem clean (ctx : EvalContext) (b : Bool) (rows : List (List Value)) :
    let run := Query.run ctx (query b) rows
    run.mismatch = false ∧ run.overflow = false ∧ run.fault = .none := by
  apply (Query.run_clean_iff ctx (query b) rows rfl (Query.bindWindow_literal _ _ rfl rfl)).mpr
  refine ⟨?_, rfl, ?_⟩
  · rw [Query.fails_ungrouped ctx rfl rfl (by simp [query])]
    rfl
  · change (false || (Resolved.anyMayFail ctx ([] :: rows) [predicate b] ||
        Resolved.anyMayFail ctx (Resolved.filtered ctx (query b) rows ++ [[]]) [])) = false
    simp only [Bool.false_or, Bool.or_eq_false_iff, Resolved.anyMayFail, List.any_eq_false]
    simp [Resolved.Expr.mayFailOn, predicate_clean]

/-- For either polarity in any context and table, the only ranking contains
one group with one count of all selected occurrences, including zero.
Proof sketch: specialize the ungrouped result rule and use {name}`predicate_truth`.
The scan is a permutation of the stored rows even after filtering. -/
private theorem single (c : EvalContext) (b : Bool) (t : Table) :
    Query.possibleResults c (query b) (sourceRows t) =
      [[Bags.Bag.ofList [[.integer (t.rows.filter (selected b)).length]]]] := by
  rw [Query.possibleResults_ungrouped c rfl rfl rfl rfl rfl rfl rfl rfl]
  change [[Bags.Bag.ofList [[Value.integer (Resolved.filtered c (query b) (sourceRows t)).length]]]] = _
  simp [Resolved.filtered, sourceRows, query, List.filter_map, Function.comp_def, predicate_truth,
    (t.scanRows_perm.filter (selected b)).length_eq]

/-- The reference can list every result for any input and polarity.
Proof sketch: the aggregate column needs no choice of representative. -/
private theorem listableOn (ctx : EvalContext) (b : Bool) (rows : List (List Value)) :
    Query.listableOn ctx (query b) rows = true := by rfl

/-- The reference detects no overflow for either count on any input.
Proof sketch: COUNT has no overflow exit in the model. -/
private theorem overflow (ctx : EvalContext) (b : Bool) (rows : List (List Value)) :
    Query.overflowOn ctx (query b) rows = some false := by rfl

/-- For any database, counters and run, this count uses no nested reader.
Proof sketch: there are no subqueries or outer aggregate slots. -/
private theorem branch (b : Bool) (db : Database) (c : Counters)
    (ran : Option (SourceRows × Resolved.QueryRun)) :
    (query b).nestedAnswer [] (statementContext 0 c [] db []) db none ran = none := by rfl

/-- When slot zero exists, either count passes the reference support check
for any counters. Proof sketch: supply the single source and reduce the
readiness check using the fault and overflow equations. -/
private theorem described (c : Counters) (b : Bool) (db : Database) (t : Table)
    (slot : db.table 0 = some t) : (query b).described 0 c [] db [] = true := by
  let ctx := statementContext 0 c [] db []
  have src := Query.source_first ctx (query b) db 0 t rfl slot
  have ran := Query.runOn_of_source (query b) 0 c [] db [] none _ src
  have safe := clean ctx b (sourceRows t)
  rw [Query.described_eq]
  dsimp only
  rw [branch, ran]
  change ((Query.readinessWith ctx (query b) _ (Query.run ctx (query b) (sourceRows t)) != .refused)
      && _) = true
  simp only [Query.readinessWith, safe.1, safe.2.2, overflow]
  rfl

/-- Given the table at slot zero, either count produces the canonical
one-row descriptor with the selected cardinality, for any counters.
Proof sketch: exclude the nested and unlisted paths and apply the reference
clean-output equation to the single possible ranking. -/
private theorem output (c : Counters) (b : Bool) (db : Database) (t : Table)
    (slot : db.table 0 = some t) :
    (query b).outputOn 0 c [] db [] =
      .rows (Bags.Ranked.canon [Bags.Bag.ofList [[Value.integer (t.rows.filter (selected b)).length]]]) := by
  let ctx := statementContext 0 c [] db []
  have src := Query.source_first ctx (query b) db 0 t rfl slot
  have safe := clean ctx b (sourceRows t)
  unfold ctx at src
  have listed : (query b).permittedOn 0 c [] db [] = none := by
    unfold Query.permittedOn
    dsimp only
    rw [branch]
    simp only [Query.listable, src, listableOn, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  rw [Query.outputOn_clean _ _ _ _ _ _ _ (query b) (branch _ _ _ _) src rfl safe.1 safe.2.1
    (by rw [show (Query.run ctx (query b) (sourceRows t)).fault = .none from safe.2.2]; decide) listed]
  rw [single, Output.ofResults_singleton]

/-- At every state, a statement without bindings resolved to this count
with its table present has a single continuing reference step. It returns
the canonical count descriptor and keeps the connection unchanged.
Proof sketch: the query reads no counters or clock. Apply the reference
query step equation and the support and output facts. -/
theorem step (ctx : ResolveContext) (s : State) (stmt : Syntax.Statement) (b : Bool) (t : Table)
    {after : ResolveState}
    (found : resolveStatement ctx s.connection.resolveState stmt = .ok (.query (query b) [], after))
    (slot : s.connection.state.database.table 0 = some t) :
    runScriptStep ctx s.clock s.index s.connection stmt [] =
      .continued (.rows (Bags.Ranked.canon [Bags.Bag.ofList [[Value.integer
          (t.rows.filter (selected b)).length]]])) s.connection [] := by
  have clock : statementClock s.clock s.index (.query (query b) []) = some 0 := rfl
  have reads : (Resolved.Statement.query (query b) []).counterReads = [] := rfl
  rw [runScriptStep_query_eq found]
  simp only [clock, reads, Counters.firstUnknown_nil, described _ b _ t slot, ite_true, output _ b _ t slot]

/-- For every count and permission predicate, this descriptor permits just
the corresponding singleton row. Proof sketch: remove canonicalization and
use that a singleton list has just one permutation. -/
private theorem answer (permits : Bags.Ranked (List Value) → Prop) (n : Nat) (x : Reply) :
    Reply.Allowed permits (.rows (Bags.Ranked.canon [Bags.Bag.ofList [[Value.integer n]]])) x ↔
      x = .rows [[.integer n]] := by
  cases x with
  | rows values =>
    rw [Reply.Allowed, Output.Permits, Bags.Ranked.arrange_canon, Bags.Ranked.arrange_singleton,
      Bags.Bag.arrange_ofList_iff, Reply.rows.injEq]
    simp
  | done | error => simp [Reply.Allowed]

/-- For every context and state, if resolution gives the specified count
and slot zero holds the table, the request without bindings admits exactly
the selected cardinality in one row. The connection stays unchanged and the
index advances once. Proof sketch: {name}`step` fixes the sole execution.
The ranking permits only the stated reply. -/
theorem admits (ctx : ResolveContext) (s : State) (stmt : Syntax.Statement) (b : Bool) (t : Table)
    {after : ResolveState}
    (found : resolveStatement ctx s.connection.resolveState stmt = .ok (.query (query b) [], after))
    (slot : s.connection.state.database.table 0 = some t) (record : Run State Event Unit Reply) :
    Admits ctx s ⟨stmt, []⟩ record ↔ record = returned ⟨stmt, []⟩
      (.rows [[.integer (t.rows.filter (selected b)).length]]) (s.advance s.connection) := by
  unfold Admits
  simp only [step ctx s stmt b t found slot, RunStep.executions, List.mem_singleton,
    exists_eq_left, answer]

end SqliteMigration.CleanupCount
