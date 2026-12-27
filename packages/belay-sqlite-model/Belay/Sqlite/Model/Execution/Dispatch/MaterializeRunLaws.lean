module

public import Belay.Sqlite.Model.Execution.Dispatch.MaterializeEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.Materialize
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Connect ordinary CTAS execution to every physical witness of the fresh
assignment. An exhausted ordinary listing keeps its explicit gap. -/

namespace Belay.Sqlite.Model

variable {database db frame : Database} {target : Nat} {name : Identifier} {shape : CatalogTable}
  {flex : List Bool} {sample : SourceProduction} {q : Resolved.Query} {subs : List Resolved.Query}
  {clock : Int} {counts : Counters} {params : List Value}

/-- For any nonempty ordinary CTAS attempt list, the effects are the
mapped production outcomes, and readiness requires every effect to
be modeled. An empty or refused list gives no guarantee.
Proof sketch: unfold the ordinary producer and combine the primary
effect with the alternatives. -/
private theorem materializeRun_listing
    {attempts : List (Option SourceProduction)}
    (listing : (q.copyAttempts (Resolved.statementContext clock counts params frame subs)
      frame).map List.eraseDups = some attempts)
    (nonempty : attempts ≠ []) (database : Database) (target : Nat) (name : Identifier)
    (shape : CatalogTable) (flex : List Bool) :
    let run := materializeRun clock counts params target name shape flex q subs database frame
    run.effects = attempts.map (fun x => match x with
      | none => .error (.unmodeled, database)
      | some prod => materializeEffect database target name shape flex prod) ∧
    run.ready = run.effects.all Effect.isModeled := by
  cases attempts with
  | nil => contradiction
  | cons first rest =>
    simp [materializeRun, listing, StatementRun.effects, Function.comp_def]
    exact ⟨by cases first <;> rfl, fun a _ => by cases a <;> rfl⟩

/-- For every query, context, frame and successful free copy to a target
without unique keys, suppose the sample materializes successfully. The
ordinary run gives one of these outcomes.

* It is ready, and its effects are precisely the successful installations
  of all witnesses obtained by permuting the fresh assignment's pool.
* It is incomplete, retaining the sample's successful database followed
  by an unmodeled effect with the original database.

For example, the first case covers repeated payloads without assuming
that storage conversion is injective. Failure of a premise gives no
guarantee. Proof sketch: use the actual deduplicated attempts. In the
complete case every order passes the same admission checks. Lift the
source permutations through storage conversion. The gap case evaluates
the two retained entries directly. -/
theorem materializeRun_freeCopy
    (hit : q.freeCopy (Resolved.statementContext clock counts params frame subs) frame = some sample)
    (free : (database.createTableWithSequence name shape).keys target ⟨shape, []⟩ = [])
    (success : materializeEffect database target name shape flex sample = .ok db) :
    let run := materializeRun clock counts params target name shape flex q subs database frame
    let group := Bags.Assignment.fresh 1 (sample.rows.map (materializedValues shape.columns flex))
    let created := database.createTableWithSequence name shape
    (run.ready = true ∧ ∀ effect, effect ∈ run.effects ↔
      ∃ values, values.Perm group.pool ∧
        effect = .ok (created.setRows target (RowAssignment.witness { group with pool := values }))) ∨
    (run.ready = false ∧ run.effects = [.ok db, .error (.unmodeled, database)]) := by
  intro run group created
  obtain ⟨attempts, listing, complete | gap⟩ := q.freeCopy_attempts _ _ hit
  · have member := (complete (some ⟨sample.rows, none⟩)).mpr ⟨_, List.Perm.refl _, rfl⟩
    obtain ⟨effects, ready⟩ := materializeRun_listing listing
      (List.ne_nil_of_mem member) database target name shape flex
    have exactOrders (effect : Effect) : effect ∈ run.effects ↔
        ∃ order, order.Perm sample.rows ∧
          effect = .ok (created.setRows target (materializedRows shape.columns flex order)) := by
      unfold run
      rw [effects, List.mem_map]
      constructor
      · rintro ⟨x, mem, rfl⟩
        obtain ⟨order, perm, rfl⟩ := (complete x).mp mem
        exact ⟨order, perm, materializeEffect_perm free success perm⟩
      · rintro ⟨order, perm, rfl⟩
        exact ⟨some ⟨order, none⟩, (complete _).mpr ⟨order, perm, rfl⟩,
          materializeEffect_perm free success perm⟩
    left
    constructor
    · unfold run
      rw [ready, List.all_eq_true]
      intro e mem
      obtain ⟨order, _, rfl⟩ := (exactOrders e).mp mem
      rfl
    · intro e
      rw [exactOrders]
      constructor
      · rintro ⟨order, perm, rfl⟩
        obtain ⟨vs, hv, eq⟩ := (materialized_witness_iff shape.columns flex sample.rows
          (materializedRows shape.columns flex order)).mpr ⟨order, perm, rfl⟩
        exact ⟨vs, hv, by rw [eq]⟩
      · rintro ⟨vs, hv, rfl⟩
        obtain ⟨order, perm, eq⟩ := (materialized_witness_iff shape.columns flex sample.rows
          (RowAssignment.witness { group with pool := vs })).mp ⟨vs, hv, rfl⟩
        exact ⟨order, perm, by rw [eq]⟩
  · right
    subst attempts
    obtain ⟨effects, ready⟩ := materializeRun_listing listing
      (by simp) database target name shape flex
    unfold run
    rw [ready, effects]
    simp [success, Effect.isModeled]

end Belay.Sqlite.Model
