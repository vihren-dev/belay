import Belay.Sqlite.Claims.ScanCertificate
import Belay.Sqlite.Claims.Reads

set_option doc.verso true

/-! Fuse a plain DELETE into the following scan and certify its step for the script compiler. -/

namespace Belay.Sqlite.CompiledScript
open Model hiding Database

/-- Give the next statement the surviving rows of the target table and the original scans of other tables. -/
def afterDelete (src : Sources) (pos : Nat) (selectedBy : List Value → Bool) : Sources :=
  fun n => if n = pos then (src pos).filter (fun r => !selectedBy r) else src n

/-- Compile the DELETE predicate with its own bindings. An absent WHERE selects every row. -/
def selectedBy (p : Option Resolved.Expr) (args : List Value) : List Value → Bool :=
  (Filter.whereClause args false p).accepts []

/-- The DELETE selects precisely the rows accepted by its compiled filter.
Proof sketch: specialize the filter correctness law to a positive WHERE. -/
theorem selectedBy_eq (p : Option Resolved.Expr) (args row : List Value) :
    selectedBy p args row = Resolved.conditionKeeps p (.bound args) row := by
  simp [selectedBy, Filter.accepts_where]

/-- Fuse a preceding DELETE into the scan at compilation time. -/
def Plan.prependDelete (next : Plan) (pos : Nat) (p : Option Resolved.Expr) (args : List Value) : Plan :=
  if next.pos = pos then { next with filter := (Filter.whereClause args true p).both next.filter } else next

/-- A fused scan reads exactly the surviving rows. Proof sketch: the two independent
acceptance conditions are the conjunction of the original filters. -/
theorem Plan.run_prependDelete (next : Plan) (pos : Nat) (p : Option Resolved.Expr) (args : List Value)
    (src : Sources) : (next.prependDelete pos p args).run src = next.run (afterDelete src pos (selectedBy p args)) := by
  by_cases same : next.pos = pos
  · simp only [prependDelete, same, ite_true, run, Filter.rows_eq, afterDelete, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro r _
    simp [Filter.accepts_both, Filter.accepts_where, selectedBy_eq, Bool.and_comm]
  · simp [prependDelete, same, run, afterDelete]

/-- A plain, calm DELETE reports the number of matching rows and establishes the inputs for the
next statement. Proof sketch: use the exact DELETE step and its fault-free filter, then apply
the scan law for the changed table and preserve the scans of every other table. -/
theorem deleteStep {catalog : Database} {stmt : Syntax.Statement} {p : Option Resolved.Expr}
    {pos : Nat} {shape : CatalogTable} {after : ResolveState} (args : List Value)
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState stmt =
      .ok (.delete pos p [] [] none, after))
    (located : catalog.raw.catalog.tableAt pos = some shape)
    (calm : (Resolved.Statement.delete pos p [] [] none).Calm)
    {s src} (input : Inputs catalog s src) :
    (send ⟨[(stmt, args)]⟩).check (fun _ next =>
      next.outputs.getLast? = some (.done ((src pos).filter (selectedBy p args)).length) ∧
      Inputs catalog next (afterDelete src pos (selectedBy p args))) s := by
  let db := s.connection.state.database
  let t : Table := ⟨shape, db.rows.getD pos []⟩
  have cat : db.catalog = catalog.raw.catalog := congrArg ResolveState.catalog input.names
  obtain ⟨present, original⟩ := input.table located
  change db.table pos = some t at present
  change (Resolved.sourceRows t).Perm (src pos) at original
  have aligned : pos < db.rows.length := by
    rw [input.valid.1.admitted.rowsShaped.1, cat]
    apply Nat.lt_of_not_ge
    intro outside
    simp [Catalog.tableAt, List.getElem?_eq_none outside] at located
  have found := resolved
  rw [← input.names] at found
  let ctx := Resolved.EvalContext.bound args
  have ready : deleteJsonReady ctx t p [] = true := by
    apply PlainDeleteCoverage.ready_of_rows
    intro row _
    apply List.any_eq_false.mpr
    intro e mem
    have safe := (calm e (by simpa [Resolved.Statement.clockExpressions, Resolved.WriteRules.expressions] using mem)).1
    have quiet : ctx.Quiet := fun _ _ => rfl
    unfold Resolved.Expr.mayFailOn
    rw [Resolved.Expr.fault_of_plain_at _ row (quiet.at row) (fun _ => ⟨rfl, rfl⟩) e safe]
    decide
  have step := runScriptStep_plainDelete_eq (clock := s.clock) (index := s.index) (parameters := args) found
  simp only [PlainDeleteCoverage.timed_without_read calm.readsClock, calm.counterReads, Counters.firstUnknown_nil,
    Counters.view_nil, show s.connection.state.database.table pos = some t from present,
    Resolved.subqueriesPlain, List.all_nil, Bool.true_and,
    show Resolved.statementContext 0 {} args s.connection.state.database [] = ctx from rfl, ready, ite_true] at step
  apply Sql.check_send_of_rule step input.valid rfl
  refine Sql.sendReached_single (by intros; simp) ?_
  intro valid
  constructor
  · simp only [ExecutionContext.next, List.getLast?_append, List.getLast?_cons, Option.some_or]
    change some (Output.done _) = some (Output.done _)
    simp only [Option.some.injEq, Output.done.injEq]
    have count := (original.filter (selectedBy p args)).length_eq
    have selects : LiteralData.selected ctx p = fun row => selectedBy p args row.values := by
      funext row
      exact (selectedBy_eq p args row.values).symm
    rw [selects]
    simpa only [Resolved.sourceRows, List.filter_map, List.length_map, Function.comp_def] using count
  · refine ⟨input.names, valid, ?_⟩
    intro n
    change (scans (db.setRows pos (LiteralData.deleted ctx t p).rows) n).Perm _
    by_cases h : n = pos
    · subst n
      have effect := (Resolved.sourceRows_deleted t ctx p).trans
        (original.filter (fun row => !Resolved.conditionKeeps p ctx row))
      simpa [scans, Model.Database.table_setRows _ present aligned, afterDelete, selectedBy_eq,
        LiteralData.deleted, t, ctx] using effect
    · simpa [scans, Model.Database.table_setRows_other _ _ h, afterDelete, h, db] using input.agree n

end Belay.Sqlite.CompiledScript

namespace Belay.Sqlite
open Model hiding Database
open CompiledScript

/-- All final replies of an unordered SELECT with this bag of rows. -/
def LastOutputPlan.rowBag (rows : List (List Value)) : Option (Option Reply) → Prop :=
  listed (Output.bag rows)

/-- A bag admits precisely its permutations. Proof sketch: remove canonicalization
and unpack the single tie group. -/
theorem LastOutputPlan.rowBag_rows_iff (xs ys : List (List Value)) :
    rowBag xs (some (some (.rows ys))) ↔ ys.Perm xs := by
  simp [rowBag, listed, Reply.Allowed, Output.Permits, Output.bag, Bags.Ranked.arrange_canon,
    Bags.Bag.ofList_eq_iff]

/-- Last-reply profiles of two bags agree exactly when the lists are permutations.
Proof sketch: the left list must be admitted by both. Conversely a permutation
gives equal descriptors. -/
theorem LastOutputPlan.rowBag_eq_iff (xs ys : List (List Value)) :
    rowBag xs = rowBag ys ↔ xs.Perm ys := by
  constructor
  · intro same
    rw [← rowBag_rows_iff, ← same, rowBag_rows_iff]
  · intro perm
    simp only [rowBag, (Output.bag_eq_iff_perm xs ys).mpr perm]

/-- Compile the table, its selection and its projection separately so preceding writes
can fuse their restrictions with the SELECT before the scan runs. -/
private def selectPlan (pos : Nat) (q : Resolved.Query) (args : List Value) : Plan :=
  ⟨pos, Filter.whereClause args false q.filter, .project q.columns args⟩

/-- The plan produces the model's projected bag. Proof sketch: use the filter acceptance
law and the correctness of each compiled scalar. -/
private theorem selectPlan_eq (pos : Nat) (q : Resolved.Query) (args : List Value) (src : Sources) :
    (selectPlan pos q args).run src = Output.bag
      ((Resolved.filtered (.bound args) q (src pos)).map (q.rowOutput (.bound args))) := by
  simp only [selectPlan, Plan.run, ScanOutput.run, Filter.rows_eq, List.map_map]
  have accepts : (Filter.whereClause args false q.filter).accepts [] = Resolved.conditionKeeps q.filter (.bound args) := by
    funext r
    simp [Filter.accepts_where]
  rw [accepts]
  congr 1
  apply List.map_congr_left
  intro row _
  apply List.map_congr_left
  intro col _
  cases col <;> simp [compileColumn, CompiledExpr.run_compile, Resolved.Expr.eval]

/-- A simple, calm SELECT returns the plan output from every matching context. Proof sketch:
resolve on the shared catalog, apply the unordered execution rule, and transport the filter
and projection through the input scan permutation. -/
private theorem selectStep {catalog : Database} {stmt : Syntax.Statement} {args : List Value}
    {q : Resolved.Query} {pos : Nat} {shape : CatalogTable} {after : ResolveState}
    (select : stmt.asQuery?.isSome = true)
    (resolved : resolveStatement runContext (catalog.raw.connection {}).resolveState stmt = .ok (.query q [], after))
    (simple : q = Resolved.Query.simple [.first pos] q.filter q.columns q.names)
    (calm : (Resolved.Statement.query q []).Calm) (located : catalog.raw.catalog.tableAt pos = some shape) :
    Checked (selectPlan pos q args) ⟨[(stmt, args)]⟩ catalog := by
  intro start src input
  obtain ⟨present, original⟩ := input.table located
  let ctx := Resolved.EvalContext.bound args
  have perm := (original.filter (fun r => q.filter.all (fun e => Resolved.truthy (e.eval ctx r)))).map (q.rowOutput ctx)
  have output : (runScriptStep runContext start.clock start.index start.connection stmt args).output =
      (selectPlan pos q args).run src := by
    rw [← input.names] at resolved
    rw [runScriptStep_output_of_resolved resolved]
    obtain ⟨filter, columns, names, rfl⟩ :
        ∃ f cs ns, q = Resolved.Query.simple [.first pos] f cs ns := ⟨_, _, _, simple⟩
    rw [resolvedStepOutput_calm_unordered _ _ _ _ calm rfl rfl rfl rfl rfl rfl
      (Resolved.Query.source_first _ _ _ _ _ rfl present) (by intro impossible; cases impossible)
      (by simp [Resolved.Query.overflowOutcome, Resolved.Query.simple]) rfl
      (Resolved.Query.permittedOn_of_plain rfl rfl),
      Resolved.Query.results_plain_unordered _ rfl rfl rfl rfl rfl rfl]
    rw [selectPlan_eq]
    exact (Output.bag_eq_iff_perm _ _).mpr perm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, form⟩ := Syntax.Statement.select_of_asQuery select
  apply Sql.check_send_select form
  · cases step : runScriptStep runContext start.clock start.index start.connection stmt args with
    | ended => rw [step] at output; cases output
    | continued => exact ⟨_, _, _, rfl⟩
  · intro selected choice
    simp [ExecutionContext.next, output]

/-- Resolve each statement on the catalog. Compose a plain DELETE with the remaining plan,
or return its affected-row count when it is the final statement. -/
private def compileSteps? (catalog : Database) : (stmts : List (Syntax.Statement × List Value)) →
    Option { p : Plan // Checked p ⟨stmts⟩ catalog }
  | [] => none
  | (stmt, args) :: rest => do
    match h : resolveStatement runContext (catalog.raw.connection {}).resolveState stmt with
    | .ok (.delete pos filter [] [] none, _) =>
      match located : catalog.raw.catalog.tableAt pos with
      | some _ =>
        if calm : (Resolved.Statement.delete pos filter [] [] none).Calm then
          have step {s src} (i : Inputs catalog s src) := deleteStep args h located calm i
          match tailEq : rest with
          | [] => return ⟨⟨pos, Filter.whereClause args false filter, .count⟩,
              by
                subst rest
                intro s src input
                apply Sql.check_mono (step input)
                intro _ _ result
                simpa only [Plan.run, ScanOutput.run, Filter.rows_eq, selectedBy] using result.1⟩
          | second :: tail =>
            let next ← compileSteps? catalog rest
            return ⟨next.val.prependDelete pos filter args, by
              subst rest
              intro s src input
              apply (check_send_append ⟨[(stmt, args)]⟩ ⟨second :: tail⟩ _ s).2
              rw [Plan.run_prependDelete]
              exact Sql.check_mono (step input) (fun _ _ result => next.property _ _ result.2)⟩
        else none
      | none => none
    | .ok (.query q [], _) =>
      if tailEq : rest = [] then
        let [.first pos] := q.sources | none
        match located : catalog.raw.catalog.tableAt pos with
        | some _ =>
          if ready : stmt.asQuery?.isSome = true ∧
              q = Resolved.Query.simple [.first pos] q.filter q.columns q.names ∧ (Resolved.Statement.query q []).Calm then
            return ⟨selectPlan pos q args, by subst rest; exact selectStep ready.1 h ready.2.1 ready.2.2 located⟩
          else none
        | none => none
      else none
    | _ => none

/-- The certified scan data for a script. This form supports structural plan comparisons. -/
def Script.compileScan? (s : Script) (catalog : Database) : Option {p : Plan // Checked p s catalog} := do
  let plan ← compileSteps? catalog s.statements
  return ⟨plan.val.pruneEmpty, fun state src input => by
    simpa only [Plan.run_pruneEmpty] using plan.property state src input⟩

/-- For two plans checked for their scripts on one catalog, equal plan data give
{name}`Script.SameLastOn` on that catalog. Proof sketch: the compiler certificates give
the two outputs, then the data equality identifies their evaluations. -/
theorem CompiledScript.same_of_eq {p q : Plan} {a b : Script} {catalog : Database}
    (left : Checked p a catalog) (right : Checked q b catalog) (same : p = q) : a.SameLastOn b catalog := by
  subst q
  exact (LastOutputPlan.sameLastOn_iff (correct left) (correct right)).mpr (fun _ _ _ _ => rfl)

/-- Compile a sequence of plain DELETEs with an optional final single-table SELECT,
or one SELECT. Each plan carries its last-output certificate for the supplied catalog. -/
def Script.compileLastOutput? (s : Script) (catalog : Database) :
    Option { p : LastOutputPlan // p.Correct s catalog } := do
  let plan ← s.compileScan? catalog
  return ⟨asLast plan.val, correct plan.property⟩

end Belay.Sqlite
