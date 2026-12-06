import Belay.Sqlite.Model.Schema.Dispatch.ExpressionTableRun
import Belay.Sqlite.Model.Queries.Steps.NestedDemand
import Belay.Sqlite.Model.Queries.Evaluation.SettledRunLaws

set_option doc.verso true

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

/-- Exhausted fuel serves exactly the raw context's empty subquery runs for all outer rows.
The statement bindings agree by definition, and the caller retains its aggregate slots. -/
theorem ExpressionRoot.withTable_zero {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) :
    p.withTable base db initial t 0 =
      { subqueryContext base.clock base.counters base.parameters db p.subs initial 0 with
        aggregates := base.aggregates } := rfl

/-- At successor depth every lookup uses the table with exactly the predecessor stack.
This is the lookup field in the new head of the stack. -/
theorem ExpressionRoot.withTable_succ {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n i : Nat)
    (row : List Value) :
    (p.withTable base db initial t (n + 1)).subqueries i row =
      p.read t db initial (p.levels base db initial t n) i row := rfl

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
  | zero => rfl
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

/-- At or above the statement depth, extra fuel cannot change any lookup. Every checked body
fits strictly below the number of bodies. At depth zero this bound excludes every descriptor. -/
theorem ExpressionRoot.withTable_stable {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (m n : Nat)
    (hm : p.subs.length ≤ m) (hn : p.subs.length ≤ n) (i : Nat) (row : List Value) :
    (p.withTable base db initial t m).subqueries i row =
      (p.withTable base db initial t n).subqueries i row := by
  by_cases absent : ∀ b ∈ p.expansion.bodies, b.index ≠ i
  · rw [p.withTable_absent base db initial t m i row absent,
      p.withTable_absent base db initial t n i row absent]
  · have positive : 0 < p.subs.length := by
      apply Nat.pos_of_ne_zero
      intro empty
      apply absent
      intro b mem _
      have lt := (p.checked b mem).2.2.1
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    apply p.read_depth_eq
    intro b mem _
    have lt := (p.checked b mem).2.2.1
    omega

/-- Both certainty flags hold for every table context, at every depth and outer row. At
zero the context is plain. At a successor each branch returns a selected expression input
or the faultless empty lookup. -/
theorem ExpressionRoot.withTable_certain {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n : Nat) :
    (p.withTable base db initial t n).Certain := by
  intro i row
  cases n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n =>
    rw [withTable_succ]
    unfold read
    repeat' first | exact ⟨rfl, rfl⟩ | split | simp only [Id.run, pure, Pure.pure, expressionInput]

/-- For a single block without a compound, compare the selected sample with the raw
subquery. Assume both source readers find the same rows and source state, the window binds,
each child supplies a ranking, and the raw row-certainty test for DISTINCT passes.
On the derived-source skip the reader gets an empty, faultless result,
even if the raw reader observes a fault in a result expression. Otherwise its rows, fault
and ending agree with the raw reader. The selected input has all three certainty flags.

Proof sketch: unfold the two readers on the common source. Flattening the selected window
gives the block's rows. Check the overflow and expression fault cases of the bound run. -/
theorem Query.expressionInput_sample {q bound : Query} (ctx : EvalContext) (db : Database)
    (initial : Option Database) (outer : List Value) (seed src : SourceRows)
    (children : List (Query × Option NestedResult)) (single : q.compound = none)
    (source : q.sourceAfter ctx outer db initial = some src)
    (joined : q.joinOccurrences ctx db initial q.sources children seed = some (.ok src))
    (binds : q.bindWindow ctx.parameters = some bound)
    (ranked : children.all (fun (_, r) => r.any (·.hasRanking)) = true)
    (settled : bound.distinctRowsCertain ctx src.rows = true) :
    expressionInput (q.runBlockOccurrences ctx db initial seed {} (fun _ => children)) none =
      (if q.skipsDerived ctx then { rows := [], fault := .none } else
        { q.subqueryRun ctx db outer initial with
          firstCertain := true, rowsCertain := true, sourceCertain := true }) := by
  cases skip : q.skipsDerived ctx with
  | true => simp [runBlockOccurrences, skip, expressionInput, selectFirst]
  | false =>
    obtain ⟨limit, offset, shape⟩ := Query.bindWindow_some _ q bound binds
    have single' : bound.compound = none := by rw [shape]; exact single
    have binds' := Query.bindWindow_literal ctx.parameters bound (by rw [shape]) (by rw [shape])
    have grouped : bound.groupBy = q.groupBy := by rw [shape]
    simp only [runBlockOccurrences, skip, Bool.false_eq_true, ↓reduceIte, binds,
      Option.isNone_some, Bool.false_and, joined, bind, Option.bind, pure, Option.map_some,
      Option.getD_some, Option.isSome_some, ranked, Bool.and_self, expressionInput, selectFirst,
      Query.flatten_windowGroups, Query.subqueryRun, source, Query.run, single,
      Query.settledRun_single ctx bound src.rows (single := single') (window := binds')
        (readsOrder := false), settled, grouped, QueryRun.blockEnding]
    cases bound.fails ctx src.rows <;> cases bound.mustFail ctx src.rows <;>
      cases bound.mayFail ctx src.rows <;> cases src.fault <;> rfl

/-- For every clock, connection state, binding list, database pair and list of query bodies,
the statement context starts with an empty list of aggregate values. Both cases of the
depth recursion start a fresh aggregate scope. -/
theorem statementContext_aggregates (clock : Int) (counters : Counters) (params : List Value)
    (db : Database) (subs : List Query) (initial : Option Database) :
    (statementContext clock counters params db subs initial).aggregates = [] := by
  unfold statementContext
  cases subs.length <;> rfl

/-- For every root, context, database pair and certificate, suppose the root has no expression
bodies and the context has no aggregate values. Then {name}`ExpressionRoot.run` gives the
first result of {name}`Occurrences.run` on its tree and structural choices in that context,
without lower levels. Its table has no effect. Both empty lists select this branch. -/
theorem ExpressionRoot.run_without_readers {q : Query} (p : ExpressionRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : p.Cert)
    (plain : p.expansion.bodies = []) (fresh : ctx.aggregates = []) :
    p.run ctx db initial c = (p.tree.run ctx db initial c.1 none).head?.join := by
  simp [run, plain, fresh]

end Belay.Sqlite.Model.Resolved
