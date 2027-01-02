import SqliteMigration.CleanupCount

set_option doc.verso true

/-! Compare the reference scan for the change count with the physical
order used for storage after a plain DELETE. -/

namespace SqliteMigration.CleanupCount
open Belay.Core Belay.Sqlite Belay.Sqlite.Interaction Belay.Sqlite.Model
open BelaySqlite.Cleanup (selected predicate predicate_truth predicate_clean complement)

/-- The scan of any ordinary table is nondecreasing by rowid.
Proof sketch: specialize the stable sort law to integer comparison. -/
private theorem sorted (t : Table) (ordinary : t.shape.withoutRowid = false) :
    t.scanRows.Pairwise (fun a b => a.rowid ≤ b.rowid) := by
  have tr : ∀ a b c : Row, decide (a.rowid ≤ b.rowid) → decide (b.rowid ≤ c.rowid) →
      decide (a.rowid ≤ c.rowid) := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ => Int.le_trans
  have tot : ∀ a b : Row, (decide (a.rowid ≤ b.rowid) || decide (b.rowid ≤ a.rowid)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Int.le_total _ _
  simpa [Table.scanRows, ordinary] using
    Bags.stableSort_sorted (fun a b : Row => decide (a.rowid ≤ b.rowid)) tr tot t.rows

/-- For either polarity and any ordinary table with unique rowids, scanning
the reference deletion gives precisely the complement of the predicate in
original scan order. Proof sketch: filtering preserves sortedness and rowid
uniqueness. Both scans are permutations of the same surviving storage, and
two surviving rows with equal rowids must coincide. -/
theorem survivors (c : Resolved.EvalContext) (b : Bool) (t : Table)
    (unique : t.RowidsDistinct) (ordinary : t.shape.withoutRowid = false) :
    (LiteralData.deleted c t (some (predicate b))).scanRows =
      BelaySqlite.Cleanup.pick (!b) t.scanRows := by
  let d := LiteralData.deleted c t (some (predicate b))
  let keep := fun r => !LiteralData.selected c (some (predicate b)) r
  have perm : d.rows.Perm (t.scanRows.filter keep) := (t.scanRows_perm.filter keep).symm
  have ids : d.RowidsDistinct :=
    (List.Sublist.map Row.rowid (List.filter_sublist (p := keep) (l := t.rows))).nodup unique
  have eq : keep = selected (!b) := by
    funext r
    rw [complement, ← predicate_truth b c r]
    rfl
  rw [BelaySqlite.Cleanup.pick_eq, ← eq]
  refine List.Perm.eq_of_pairwise ?_ (sorted d ordinary) (List.Pairwise.filter keep (sorted t ordinary))
    (d.scanRows_perm.trans perm)
  intro x y hx hy le ge
  exact ids.row_eq (d.scanRows_perm.subset hx) (perm.symm.subset hy) (Int.le_antisymm le ge)

/-- For every state, if resolution yields a plain deletion with this predicate
and the table exists at slot zero, the step counts the selected occurrences
and keeps their complement in storage order. Proof sketch: specialize the
plain deletion rule using the absence of functions, clock and counter reads.
Only the count uses the scan order, a permutation of the stored rows. -/
theorem deleteStep (ctx : ResolveContext) (s : State) (stmt : Syntax.Statement) (b : Bool) (t : Table)
    {after : ResolveState}
    (found : resolveStatement ctx s.connection.resolveState stmt =
      .ok (.delete 0 (some (predicate b)) [] [] none, after))
    (slot : s.connection.state.database.table 0 = some t) :
    let n := (t.rows.filter (selected b)).length
    runScriptStep ctx s.clock s.index s.connection stmt [] =
      .continued (.done n) (s.connection.afterWrite
        (s.connection.state.database.setRows 0 (t.rows.filter (selected (!b))))
        {changes := some n, total := n}) [] := by
  let cmd := Resolved.Statement.delete 0 (some (predicate b)) [] [] none
  have clock : statementClock s.clock s.index cmd = some 0 := rfl
  have silent : s.connection.state.counters.firstUnknown cmd.counterReads = none := rfl
  have safe (c : Resolved.EvalContext) : deleteJsonReady c t (some (predicate b)) [] = true := by
    have clean : Resolved.anyMayFail c ([] :: t.rows.map Row.values) (some (predicate b)).toList = false :=
      Resolved.anyMayFail_of_safe _ _ _ (by
        intro row expr m
        simp at m
        subst expr
        simp [Resolved.Expr.mayFailOn, predicate_clean])
    rw [deleteJsonReady, clean]
    rfl
  have basic : Resolved.subqueriesPlain [] = true := rfl
  have test (c : Resolved.EvalContext) :
      LiteralData.selected c (some (predicate b)) = selected b := funext (predicate_truth b c)
  have keep : (fun r => !selected b r) = selected (!b) := (funext (complement b)).symm
  rw [runScriptStep_plainDelete_eq found]
  unfold cmd at clock silent
  simp only [clock, silent, slot, basic, safe, Bool.and_self, ite_true, LiteralData.deleted,
    test, keep, (t.scanRows_perm.filter (selected b)).length_eq]

/-- At every state with this resolved deletion and its target table, the
request without bindings admits exactly the change count and corresponding
write, with one index advance. Proof sketch: {name}`deleteStep` gives a
single execution. Its descriptor permits just the stated change count. -/
theorem deleteAdmits (ctx : ResolveContext) (s : State) (stmt : Syntax.Statement) (b : Bool) (t : Table)
    {after : ResolveState}
    (found : resolveStatement ctx s.connection.resolveState stmt =
      .ok (.delete 0 (some (predicate b)) [] [] none, after))
    (slot : s.connection.state.database.table 0 = some t) (record : Run State Event Unit Reply) :
    let n := (t.rows.filter (selected b)).length
    Admits ctx s ⟨stmt, []⟩ record ↔ record = returned ⟨stmt, []⟩ (.done n)
      (s.advance (s.connection.afterWrite
        (s.connection.state.database.setRows 0 (t.rows.filter (selected (!b))))
        {changes := some n, total := n})) := by
  let permits := runScriptPermits ctx s.clock s.index s.connection stmt []
  have one (n : Nat) (x : Reply) : Reply.Allowed permits (.done n) x ↔ x = .done n := by
    cases x <;> simp [Reply.Allowed, Output.Permits, eq_comm]
  unfold Admits
  simp only [deleteStep ctx s stmt b t found slot, RunStep.executions, List.mem_singleton, exists_eq_left]
  change (∃ x, Reply.Allowed permits _ x ∧ _) ↔ _
  simp only [one, exists_eq_left]

end SqliteMigration.CleanupCount
