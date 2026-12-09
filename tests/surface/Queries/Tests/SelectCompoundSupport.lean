import SelectCompoundInputs

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Support of the acceptance case A16 of ADR 0027, through the compound rules
({lit}`Run.query_returnsResult_compound`, {lit}`Resolved.Query.perm_of_mem_possibleResults_compound`)
over every database with the catalog of {lit}`shop`: the compound of {lit}`SELECT c.id FROM
customers c` and {lit}`SELECT o.customer_id FROM orders o` gives the rows of its operator
({lit}`CompoundOperator.combine`) over the ids of the customers and the {lit}`customer_id` of the
orders, in some order. {lit}`UNION ALL` keeps both lists with their multiplicity; {lit}`UNION`,
{lit}`INTERSECT` and {lit}`EXCEPT` keep the rows of their membership rules, each once. -/

namespace SelectCompoundCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases (cell)
open SelectJoinCases (shop customerRows orderRows shop_found partial_)

open Resolved in
/-- A definite success at the root also classifies its valid sample as successful. -/
private theorem ready_of_done {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Model.Database) (h : (root.tree.endings ctx db none none).head?.join = some .done) :
    root.readiness ctx db none = some .done := by
  obtain ⟨r, ran, law⟩ := root.tree.ending_guarantees ctx db none none 0 h
    (by decide) root.tree.sample
  change root.run ctx db none root.tree.sample = some r at ran
  have v := (Occurrences.valid_iff ..).mp (root.tree.valid_sample ctx db none none)
  obtain ⟨ending, ranking⟩ := law (v _ (by rw [root.run_singleton]; exact List.mem_singleton_self _)
    r ran)
  simp [LinkedRoot.readiness, ran, ending, ranking rfl, h]

open Resolved in
/-- Reading a column of an available table completes for every context. -/
private theorem columnTerm_ending (ctx : EvalContext) (db : Model.Database) {pos : Nat}
    (col : Nat) (name : String) (table : Table) (found : db.table pos = some table) :
    (columnTerm pos col name).leafEnding ctx db none { rows := [[]], width := 0, fault := .none } =
      .done := by
  let q := columnTerm pos col name
  let src : SourceRows := {rows := sourceRows table, width := table.shape.columns.length, fault :=
    .none}
  have joined : q.joinOccurrences ctx db none q.sources []
      {rows := [[]], width := 0, fault := .none} = some (.ok src) := by
    simp [q, columnTerm, QuerySource.first, Query.joinOccurrences, QuerySource.join, found,
      QuerySource.joinTable, src, joinRows, joinRow, joinMatches, QuerySource.matches]
  have block := q.blockEnding_of_safe ctx q src {} rfl rfl rfl rfl
    (BlockCertificate.arrangesGroups_of_valid (BlockCertificate.valid_default ctx q src.rows))
  change q.leafEnding _ _ _ _ = _
  rw [Query.leafEnding, joined]
  have nofault := q.mayFail_of_faultless ctx src.rows (by rfl)
    (fun row _ e mem => by
      have eq : q.expressions = [.column col] := rfl
      simp only [eq, List.mem_singleton] at mem
      subst e
      rfl)
  have fault : (q.run ctx src.rows).fault = .none := by
    change (if q.mustFail ctx src.rows then Fault.must
      else if q.mayFail ctx src.rows then .may else .none) = _
    simp [nofault, show q.mustFail ctx src.rows = false from rfl]
  simp [Query.readinessWith, show src.fault = .none from rfl,
    show (q.run ctx src.rows).mismatch = false from rfl,
    show q.overflowOn ctx src.rows = some false from rfl, fault, block]

/-- Compound result rule over {name}`shop`: for every operator, script that resolves to
{name}`compoundQuery` with its {name}`terms`, database with the catalog of {name}`shop`,
environment and property {lit}`Q` of a list of rows: when the operator keeps certain rows over the
{name}`customerIds` and the {name}`orderCustomerIds` ({name}`CompoundOperator.keepsCertain`), and
every permutation of the rows of the operator over them ({name}`CompoundOperator.combine`) has
{lit}`Q`, the script returns a result, and each list of rows that SQLite may give for it has
{lit}`Q` ({name}`Run.returnsLists`). Proof sketch:
{name}`Run.query_returnsResult_compound` with the term runs of {name}`terms_run`, and
{name}`Resolved.Query.perm_of_mem_possibleResults_compound`. -/
theorem compound_returns (operator : CompoundOperator) (script : Script) (one : script.statements.length = 1)
    (statement : Syntax.Statement) (head : script.statements = [(statement, [])])
    (resolves : resolveStatement runContext (shop.raw.connection {}).resolveState statement =
      .ok (.query (compoundQuery operator) terms, (shop.raw.connection {}).resolveState))
    (db : Database) (env : Env) (schema : db.HasCatalog shop)
    (certain : operator.keepsCertain [.binary] (customerIds db) (orderCustomerIds db) = true)
    (property : List (List Value) → Prop)
    (holds : ∀ rows, rows.Perm (operator.combine [.binary] (customerIds db) (orderCustomerIds db)) →
      property rows) :
    (db.run (query script one) env).returnsLists property := by
  have resolved : resolveStatement runContext (db.raw.connection env.counters).resolveState statement =
      .ok (.query (compoundQuery operator) terms, (db.raw.connection env.counters).resolveState) := by
    rw [SelectJoinCases.shop_state db env schema]
    exact resolves
  obtain ⟨firstRows, firstDone, secondRows, secondDone⟩ := terms_run db schema
  have shape : (compoundQuery operator).compound = some { first := 0, rest := [(operator, 1)], collations := [.binary] } :=
    rfl
  let q := compoundQuery operator
  let conn := db.raw.connection env.counters
  let counts := conn.state.counters.view (Resolved.Statement.query q terms).counterReads
  let ctx := conn.queryContext [] q terms
  have ctxeq : ctx = Resolved.EvalContext.statement [] db.raw terms :=
    Connection.queryContext_calm _ _ _ _ (by
      unfold Resolved.Statement.Calm
      cases operator <;> decide +kernel)
  have old : (q.runOn 0 counts [] db.raw terms).isSome &&
      q.readyWith terms ctx (q.runOn 0 counts [] db.raw terms) := by
    have same : Resolved.statementContext 0 counts [] db.raw terms = ctx := rfl
    have ended := Resolved.Compound.ending_done (Resolved.EvalContext.statement [] db.raw terms)
      _ [] (query := q) (show q.bindWindow _ = some q from rfl)
      (by simp [Resolved.Compound.terms, firstDone, secondDone] : ∀ i ∈
        (Resolved.Compound.mk 0 [(operator,1)] [.binary]).terms, _)
    simp [q, Resolved.Query.runOn, same, ctxeq, Resolved.Query.readyWith,
      Resolved.Query.source_none _ (compoundQuery operator) db.raw rfl,
        Resolved.Query.readinessWith, Resolved.Query.overflowOn,
      Resolved.Query.run, shape, Resolved.Query.compoundRun, ended, Resolved.Query.refusesDistinct,
      Resolved.Compound.combined, Resolved.combinedRows, firstRows, secondRows, certain,
      Resolved.Query.distinctSettled]
    cases operator <;> decide +kernel
  have dispatch : q.nestedAnswer terms ctx db.raw none (q.runOn 0 counts [] db.raw terms) =
      none := by
    have structural : q.readerRoot? terms ctx = none := by cases operator <;> rfl
    rw [Resolved.Query.nestedAnswer, structural]
    let root := (q.link? terms).get (by cases operator <;> decide +kernel)
    have linked : q.link? terms = some root := (Option.some_get _).symm
    have ends : root.readiness ctx db.raw none = some .done := by
      obtain ⟨customers, orders⟩ := shop_found db schema
      have t0 := Database.table_of_findTable db.raw _ _ _ customers
      have t1 := Database.table_of_findTable db.raw _ _ _ orders
      apply ready_of_done
      have kids : root.children = .cons (columnTerm 0 0 "id") .nil
          (.cons (columnTerm 1 1 "customer_id") .nil .nil) := by cases operator <;> rfl
      have l := columnTerm_ending ctx db.raw 0 "id" _ t0
      have r := columnTerm_ending ctx db.raw 1 "customer_id" _ t1
      change ((Resolved.Occurrences.cons q root.children .nil).endings ctx db.raw none
        none).head?.join = _
      rw [kids]
      let ends := [some Resolved.RunEnd.done, some .done]
      let children := Resolved.Occurrences.cons (columnTerm 0 0 "id") .nil
        (.cons (columnTerm 1 1 "customer_id") .nil .nil)
      let seed : Resolved.SourceRows := {rows := [[]], width := 0, fault := .none}
      have childOk : children.endings ctx db.raw none (some []) = ends := by
        change [some ((columnTerm 0 0 "id").leafEnding ctx db.raw none seed),
          some ((columnTerm 1 1 "customer_id").leafEnding ctx db.raw none seed)] =
          [some .done, some .done]
        congr 3
      change (if !((children.endings ctx db.raw none (some [])).all (· == some .done) &&
            (q.bindWindow ctx.parameters).isSome) && _ then _ else none).orElse _ = _
      have bound : q.bindWindow ctx.parameters = some q := rfl
      simp only [childOk, bound, Option.isSome_some, Bool.and_true,
        show (ends.all (· == some .done)) = true from rfl, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.orElse_none]
      change (Resolved.Compound.mk 0 [(operator,1)] [.binary]).readEndings ctx q _
        (children.endings ctx db.raw none (some [])) = _
      rw [childOk]
      cases operator <;> rfl
    have disabled : q.usesBlock terms = false := by cases operator <;> rfl
    have fixed (ran) : q.orderFixed terms ctx ran = true := by
      have own : q.ignoresRowOrder = true := by cases operator <;> rfl
      have plain : terms.all Resolved.Query.ignoresRowOrder = true := rfl
      simp [Resolved.Query.orderFixed, own, plain]
    simp [Resolved.Query.structuralAnswer, Resolved.Query.linkedAnswer, disabled, linked, ends,
      old, fixed, guard, bind, Option.bind, failure]
  unfold Run.returnsLists
  rw [Run.query_returnsResult_compound head one db env (runScriptStep_output_of_resolved resolved)
    (by unfold Resolved.Statement.Calm; cases operator <;> decide +kernel) shape
    (Resolved.Query.source_none _ _ db.raw rfl) (by simp) rfl
    (by simp [Resolved.Compound.terms, firstDone, secondDone])
    (by simp [Resolved.Compound.combined, Resolved.combinedRows, firstRows, secondRows, certain]) _
      dispatch]
  intro _ member rows arranged
  apply holds
  have perm := Resolved.Query.perm_of_mem_possibleResults_compound shape rfl rfl member arranged
  simpa [Resolved.Compound.rows, Resolved.Compound.combined, Resolved.combinedRows,
    firstRows, secondRows] using perm

/-- For every operator other than {lit}`UNION ALL`, database and result that is a permutation of
the operator's rows over the {name}`customerIds` and the {name}`orderCustomerIds`, the result has
no duplicate row. Proof sketch: {name}`Resolved.combine_pairwise` and
{name}`Resolved.nodup_of_pairwise_sameOutput`. -/
theorem nodup_of_perm {operator : CompoundOperator} (notAll : operator ≠ .unionAll) (db : Database)
    {result : List (List Value)} (perm : result.Perm (operator.combine [.binary] (customerIds db) (orderCustomerIds db))) :
    result.Nodup :=
  perm.nodup_iff.mpr (Resolved.nodup_of_pairwise_sameOutput (Resolved.combine_pairwise _ notAll _ _))

#print axioms compound_returns
#print axioms nodup_of_perm

end SelectCompoundCases
