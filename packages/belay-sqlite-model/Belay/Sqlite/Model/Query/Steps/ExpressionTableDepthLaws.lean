module

public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedLaws

public section

set_option doc.verso true

/-! Increasing the depth of a stack of expression reads preserves available answers. -/

namespace Belay.Sqlite.Model.Resolved

/-- Each depth adds one context to the stack above the zero context. Induct on the depth. -/
theorem ExpressionRoot.levels_length {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n : Nat) :
    (p.levels base db initial t n).length = n + 1 := by
  induction n <;> simp [levels, *]

/-- Discarding extra levels recovers exactly the earlier stack. Each successor adds one head. -/
theorem ExpressionRoot.levels_drop {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n extra : Nat) :
    (p.levels base db initial t (n + extra)).drop extra = p.levels base db initial t n := by
  induction extra with
  | zero => rfl
  | succ extra ih => exact ih

/-- Above a body's checked height, additional fuel gives the same result for every prefix
and certificate. Dropping the extra levels leaves the stack used at that height. -/
theorem ExpressionBody.run_at_height {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (b : ExpressionBody)
    (n : Nat) (enough : b.height ≤ n) (cells : Option (List Value)) (cert : b.tree.Cert) :
    b.run (p.levels base db initial t n) db initial cells cert =
      b.run (p.levels base db initial t b.height) db initial cells cert := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le enough
  simp [run, p.levels_length, p.levels_drop]

/-- At successor depth every lookup uses the table with exactly the predecessor stack.
This is the lookup field in the new head of the stack. -/
theorem ExpressionRoot.withTable_succ {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n i : Nat)
    (row : List Value) :
    (p.withTable base db initial t (n + 1)).subqueries i row =
      p.read t db initial (p.levels base db initial t n) i row := by rfl

/-- If every descriptor for this index fits both remaining depths, its read is the same at
either depth. An absent index has the empty run at both depths. For a supplied entry or a
sample, reduce both calls to the descriptor's height. -/
theorem ExpressionRoot.read_depth_eq {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (m n i : Nat)
    (row : List Value)
    (enough : ∀ b ∈ p.expansion.bodies, b.index = i → b.height ≤ m ∧ b.height ≤ n) :
    p.read t db initial (p.levels base db initial t m) i row =
      p.read t db initial (p.levels base db initial t n) i row := by
  unfold read
  split
  · rename_i e h
    have key := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at key
    have index := key.1
    obtain ⟨hm, hn⟩ := enough _ (List.getElem_mem ..) index
    apply congrArg (fun r => expressionInput r _)
    exact (ExpressionBody.run_at_height p base db initial t _ m hm e.cells e.inner).trans
      (ExpressionBody.run_at_height p base db initial t _ n hn e.cells e.inner).symm
  · split
    · rename_i b h
      obtain ⟨hm, hn⟩ := enough b (List.mem_of_find?_eq_some h)
        (by simpa only [beq_iff_eq] using List.find?_some h)
      simp only [ExpressionBody.run_at_height p base db initial t b m hm,
        ExpressionBody.run_at_height p base db initial t b n hn]
    · rfl

/-- A lookup without a descriptor gives the plain empty answer at every depth. Entries
can name only a descriptor in the root. Both searches therefore miss at successor depth. -/
theorem ExpressionRoot.withTable_absent {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n i : Nat)
    (row : List Value) (absent : ∀ b ∈ p.expansion.bodies, b.index ≠ i) :
    (p.withTable base db initial t n).subqueries i row = { rows := [], fault := .none } := by
  cases n with
  | zero => exact EvalContext.plain_subqueries ..
  | succ n =>
    rw [withTable_succ]
    unfold read
    split
    · rename_i e h
      have key := List.find?_some h
      simp only [Bool.and_eq_true, beq_iff_eq] at key
      exact False.elim (absent _ (List.getElem_mem ..) key.1)
    · split
      · rename_i b h
        exact False.elim (absent b (List.mem_of_find?_eq_some h)
          (by simpa only [beq_iff_eq] using List.find?_some h))
      · rfl

/-- Both certainty flags hold for every table context, at every depth and outer row. At
zero the context is plain. At a successor each branch returns a selected expression input
or the faultless empty lookup. -/
theorem ExpressionRoot.withTable_certain {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n : Nat) :
    (p.withTable base db initial t n).Certain := by
  rw [EvalContext.certain_iff]
  intro i row
  cases n with
  | zero =>
    rw [show (p.withTable base db initial t 0).subqueries i row = _ from
      EvalContext.plain_subqueries base.clock i row]
    exact ⟨rfl, rfl⟩
  | succ n =>
    rw [withTable_succ]
    unfold read
    repeat' first | exact ⟨rfl, rfl⟩ | split | simp only [Id.run, pure, Pure.pure, expressionInput]

/-- For every clock, connection state, binding list, database pair and list of query bodies,
the statement context starts with an empty list of aggregate values. Both cases of the
depth recursion start a fresh aggregate scope. -/
theorem statementContext_aggregates (clock : Int) (counters : Counters) (params : List Value)
    (db : Database) (subs : List Query) (initial : Option Database) :
    (statementContext clock counters params db subs initial).aggregates = [] := by
  unfold statementContext
  cases subs.length with
  | zero => exact EvalContext.plain_aggregates clock
  | succ => rfl

/-- For every root, context, database pair and certificate, suppose the root has no expression
bodies and the context has no aggregate values. Then {name}`ExpressionRoot.run` gives the
first result of {name}`Occurrences.run` on its tree and structural choices in that context,
without lower levels. Its table has no effect. Both empty lists select this branch. -/
theorem ExpressionRoot.run_without_readers {q : Query} (p : ExpressionRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : p.Cert)
    (plain : p.expansion.bodies = []) (fresh : ctx.aggregates = []) :
    p.run ctx db initial c = (p.tree.run ctx db initial c.1 none).head?.join := by
  simp [run, plain, fresh]

/-! Structural links embed in the expression linker with the same occurrences. -/

/-- Removing duplicate keys keeps the accumulated keys distinct when they start distinct. -/
private theorem uniqueKeys {α β} [BEq β] [LawfulBEq β] (key : α → β) (xs acc : List α)
    (ok : (acc.map key).Nodup) :
    ((List.eraseDupsBy.loop (fun a b => key a == key b) xs acc).map key).Nodup := by
  induction xs generalizing acc with
  | nil =>
    simpa [List.eraseDupsBy.loop, List.map_reverse] using
      (List.reverse_perm (acc.map key)).nodup_iff.mpr ok
  | cons x xs ih =>
    unfold List.eraseDupsBy.loop
    split
    · exact ih _ ok
    · apply ih
      simp_all
      grind
/-- Each successful expansion removes duplicate descriptor indices at its final step. -/
private theorem unique_expansion {subs : List Query} {n : Nat} {q : Query}
    {e : ExpressionExpansion} (h : q.expandReaders? subs n = some e) :
    (e.bodies.map ExpressionBody.index).Nodup := by
  rw [Query.expandReaders?] at h
  simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
  repeat' obtain ⟨_, _, h⟩ := h
  exact uniqueKeys ExpressionBody.index _ [] (by simp)
/-- Each descriptor index occurs only once in a linked root. The structural shortcut has
no descriptors. The expansion removes duplicate indices. -/
theorem ExpressionRoot.unique_indices {q : Query} (p : ExpressionRoot q) :
    (p.expansion.bodies.map ExpressionBody.index).Nodup := by
  have h := p.linked
  unfold Query.expressionExpansion? at h
  split at h
  · split at h
    · exact unique_expansion h
    · rw [← Option.some.inj h]; exact .nil
  · exact unique_expansion h

/-- Any two descriptors of a root with equal indices are equal. Their equal keys occur
at one position by {name}`ExpressionRoot.unique_indices`. -/
theorem ExpressionRoot.body_eq {q : Query} (p : ExpressionRoot q) {a b : ExpressionBody}
    (ha : a ∈ p.expansion.bodies) (hb : b ∈ p.expansion.bodies) (h : a.index = b.index) :
    a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have same := p.unique_indices.getElem_inj (i := i) (j := j)
    (hi := by simpa) (hj := by simpa)
  simp only [List.getElem_map] at same
  cases same.mp h
  rfl

end Belay.Sqlite.Model.Resolved
