module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.SchemaStepLaws
public import Belay.Sqlite.Model.Execution.Dispatch.SchemaEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaWriteLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRunPredicateLaws
import Belay.Sqlite.Model.Execution.Claims.ForeignKeyRunLaws
import Belay.Sqlite.Model.Execution.State.StatementExecutionLaws
import Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFactsLaws
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import Belay.Sqlite.Model.Resolution.Ddl.SchemaLinkLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.DropKeyLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggers
import Belay.Sqlite.Model.Execution.Dispatch.SchemaStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.SqlState

public import Belay.Sqlite.Model.Execution.Dispatch.Coverage
import all Belay.Sqlite.Model.Execution.Dispatch.Coverage
import Belay.Sqlite.Model.Execution.Dispatch.CoverageLaws

public section

set_option doc.verso true

/-! A source in another schema contributes rows but cannot replace the
destination catalog. Prove validity for every admitted execution. -/

namespace Belay.Sqlite.Model

/-- A statement is safe for the target if both conditions hold.
* Its effect satisfies {lit}`AppliedValid` under the profile limits on the target database.
* It has a {lit}`SchemaLink` to the target catalog. -/
def SchemaPlan.Safe (profile : Profile) (target : Connection) (s : Resolved.Statement) : Prop :=
  s.AppliedValid profile.limits target.state.database ∧ s.SchemaLink target.state.database.catalog

/-- For a valid target database, qualifying the diagnostic of a safe statement preserves safety.
Proof sketch: only an error changes, and it has no catalog effect. -/
theorem SchemaPlan.diagnose_safe {profile : Profile} {target : Connection}
    {s : Resolved.Statement} (written : Syntax.Statement) (slot : SchemaId)
    (valid : target.state.database.Valid profile) (safe : Safe profile target s) :
    Safe profile target (diagnose written slot s) := by
  unfold diagnose
  split
  · exact ⟨by unfold Resolved.Statement.AppliedValid; rw [Resolved.Statement.applyCatalog_eq]
              exact valid.admitted.catalogSupported,
      by rw [Resolved.Statement.schemaLink_iff, Resolved.Statement.schemaLinkFor_iff]; trivial⟩
  · exact safe

/-- In execution mode, suppose preparation succeeds and focusing on the
plan slot gives a target with valid visible and saved databases. Then
the prepared statement satisfies {name}`SchemaPlan.Safe` for that target. Proof sketch: use the resolver certificate on the focused state.
The two early exits either report an error or drop no objects. -/
theorem SchemaConnection.prepare_safe {c : SchemaConnection} {context : ResolveContext}
    {statement : Syntax.Statement} {plan : SchemaPlan} {target : Connection}
    (execution : context.mode = .execution)
    (prepared : c.prepare context statement = .ok plan)
    (focus : c.focus plan.slot = some target)
    (valid : target.state.Holds (Database.Valid context.profile)) :
    SchemaPlan.Safe context.profile target plan.statement := by
  have catalog := valid.1.admitted.catalogSupported
  have state := Connection.resolveState_valid (limits := context.profile.limits) (connection := target)
    ⟨catalog, fun saved found => (valid.2 _ found).admitted.catalogSupported⟩
  unfold prepare prepareTraced at prepared
  dsimp only at prepared
  split at prepared
  · contradiction
  split at prepared
  · cases prepared
    exact ⟨by unfold Resolved.Statement.AppliedValid; rw [Resolved.Statement.applyCatalog_eq]; exact catalog,
      by rw [Resolved.Statement.schemaLink_iff, Resolved.Statement.schemaLinkFor_iff]; trivial⟩
  · cases prepared
    exact ⟨by unfold Resolved.Statement.AppliedValid; rw [Resolved.Statement.applyCatalog_eq]
              simpa only [Catalog.drop_nil] using catalog,
      by rw [Resolved.Statement.schemaLink_iff, Resolved.Statement.schemaLinkFor_iff]; exact Catalog.DropClosed.nil _⟩
  · split at prepared
    · contradiction
    rename_i slot owner _ localTarget located
    dsimp only [Except.bind] at prepared
    split at prepared
    · contradiction
    next result resolved =>
      obtain ⟨program, after⟩ := result
      dsimp only at prepared
      split at prepared
      · contradiction
      · cases prepared
        exact ⟨by unfold Resolved.Statement.AppliedValid; rw [Resolved.Statement.applyCatalog_eq]; exact catalog,
          by rw [Resolved.Statement.schemaLink_iff, Resolved.Statement.schemaLinkFor_iff]; trivial⟩
      · cases prepared
        change c.focus slot = some target at focus
        rw [located] at focus
        cases focus
        have cert := resolveStatementRun_certificate context target.resolveState after statement program _ resolved
        apply SchemaPlan.diagnose_safe statement slot valid.1
        exact ⟨cert.applyCatalog_valid execution state, cert.link _ catalog⟩

/-- Given a safe plan statement and a valid target database, if program
expansion succeeds on the supplied images, the resulting statement is safe.
Proof sketch: the program either remains unchanged or has no catalog effect. -/
theorem SchemaPlan.program_safe {profile : Profile} {target : Connection} {plan : SchemaPlan}
    {images : Schemas Database} {s : Resolved.Statement}
    (safe : Safe profile target plan.statement)
    (valid : target.state.database.Valid profile) (ok : plan.program images = .ok s) :
    Safe profile target s := by
  unfold program at ok
  split at ok
  · cases found : checkAllSchemas images plan.statement <;> simp [found, Except.map] at ok
    subst s
    exact ⟨by unfold Resolved.Statement.AppliedValid; rw [Resolved.Statement.applyCatalog_eq]
              exact valid.admitted.catalogSupported,
      by rw [Resolved.Statement.schemaLink_iff, Resolved.Statement.schemaLinkFor_iff]; trivial⟩
  · cases ok
    exact safe

/-- A valid database remains valid under a supported rename with the
same outline. Proof sketch: specialize statement preservation to the
successful rewrite and select its only effect. -/
theorem Database.Valid.privateRename {p : Profile} {db : Database} {catalog : Catalog}
    (valid : db.Valid p) (same : db.catalog.sameOutline catalog = true)
    (supported : catalog.supported p.limits = true) :
    (db.renameWithSequence catalog).Valid p := by
  let s := Resolved.Statement.rewrite catalog
  have applied : s.AppliedValid p.limits db := by
    unfold Resolved.Statement.AppliedValid
    rw [Resolved.Statement.applyCatalog_eq]
    exact (Catalog.valid_iff_supported p.limits catalog).mpr supported
  have link : s.SchemaLink db.catalog := by
    rw [Resolved.Statement.schemaLink_iff, Resolved.Statement.schemaLinkFor_iff]
    exact same
  have kept := runStatement_valid_withSource (sourceImage := db) 0 {} [] s valid applied link rfl
  exact kept _ (List.mem_cons_self ..) _ (.inl (step_rewrite_of_keeps 0 {} [] same))

/-- If all visible and saved databases are valid and installing the
private edit succeeds, they remain valid. Proof sketch: only TEMP can
change, by a supported rename with an unchanged outline. -/
theorem SchemaConnection.installPrivate_valid {p : Profile} {c result : SchemaConnection}
    {changed : Option Catalog} (valid : Holds (Database.Valid p) c)
    (ok : c.installPrivate p changed = some result) : Holds (Database.Valid p) result := by
  cases changed with
  | none => cases ok; exact valid
  | some catalog =>
    dsimp only [installPrivate] at ok
    split at ok
    · rename_i checked
      rw [Bool.and_eq_true] at checked
      obtain ⟨same, supported⟩ := checked
      cases replaced : c.state.database.replace .temp (c.state.database.temp.renameWithSequence catalog) with
      | none => rw [replaced] at ok; contradiction
      | some images =>
        rw [replaced] at ok
        cases ok
        refine ⟨?_, valid.2⟩
        intro slot image member
        change images.get slot = some image at member
        rw [Schemas.get_replace replaced] at member
        split at member
        · cases member
          exact (valid.1 .temp _ (Schemas.get_temp _)).privateRename same supported
        · exact valid.1 _ _ member
    · contradiction

/-- Publish the selected effect with its own companion images.
Proof sketch: install the validated family before the local transition.
The saved snapshot stays valid. Rebinding may remove dependent triggers
after a successful DROP. -/
theorem SchemaPlan.finish_valid {p : Profile} {plan : SchemaPlan} {c : SchemaConnection} {target : Connection}
    {s : Resolved.Statement} {value : Int} {index : Nat} {params : List Value} {frame : Database}
    {run : StatementRun} {result : SchemaExecution}
    (valid : SchemaConnection.Holds (Database.Valid p) c) (localValid : target.state.Holds (Database.Valid p))
    (effect : run.effect.Satisfies (Database.Valid p)) (family : ValidImages p run.images)
    (ok : plan.finish p c target s value index params frame run = .ok result) :
    SchemaConnection.Holds (Database.Valid p) result.next := by
  have staged : SchemaConnection.Holds (Database.Valid p) (c.companions run) := by
    refine ⟨?_, valid.2⟩
    dsimp only [SchemaConnection.companions]
    cases found : run.images with
    | none => exact valid.1
    | some images => exact family images found
  have localAfter := (Connection.afterStep_holds target plan.after run.counts
    (SqlTransition.counted_holds run.counts (advanceWith_holds index s localValid effect))).1
  dsimp only [finish, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · contradiction
  all_goals
    split at ok
    · rename_i published found
      split at ok
      · rename_i edited installed
        cases ok
        have preserved := SchemaConnection.publish_holds staged localAfter found
        exact SchemaConnection.rebind_valid (SchemaConnection.installPrivate_valid preserved installed) _ _ _ _ _ _
      · contradiction
    · contradiction

/-- For any profile, schema plan, session, target connection, resolved
statement, clock reading, index, bindings and read frame, assume the following.

* All visible and saved session images satisfy {name}`Database.Valid`
  for the profile.
* The target connection's visible database and any saved database
  satisfy the same condition.
* Applying the statement to the visible target catalog gives a valid
  catalog under the profile limits ({name}`Resolved.Statement.AppliedValid`).

For every successful result of {name}`incompleteAttemptsWith` using
{name}`SchemaPlan.finish` on that plan and frame, all visible and saved
images of the next session are valid for the profile. Errors and an
empty list impose no condition.

Proof sketch: use {name}`insertProduction_valid` for a rule-free INSERT
and {name}`materialization_valid` for CREATE TABLE AS SELECT. Neither case
has companion writes, so {name}`SchemaPlan.finish_valid` transfers local
validity to the session. -/
theorem SchemaPlan.covered_valid {p : Profile} (plan : SchemaPlan) {c : SchemaConnection}
    {target : Connection} (s : Resolved.Statement) (value : Int) (index : Nat)
    (params : List Value) (frame : Database) (valid : SchemaConnection.Holds (Database.Valid p) c)
    (localValid : target.state.Holds (Database.Valid p)) {result : SchemaExecution}
    (applied : s.AppliedValid p.limits target.state.database)
    (member : .ok result ∈ incompleteAttemptsWith frame
      (fun stmt alt => plan.finish p c target stmt value index params frame alt.toRun)
      params target s value) : SchemaConnection.Holds (Database.Valid p) result.next := by
  unfold incompleteAttemptsWith at member
  split at member
  · dsimp only at member
    split at member
    · rename_i table orders lookup _
      obtain ⟨prod, _, built⟩ := List.mem_map.mp member
      cases prod with
      | none => contradiction
      | some source =>
        simp only [insertOrderAttempt] at built
        split at built
        · rename_i ready
          simp only [Bool.and_eq_true] at ready
          obtain ⟨⟨⟨⟨main, _⟩, plain⟩, _⟩, json⟩ := ready
          refine SchemaPlan.finish_valid valid localValid ?_ ?_ built
          · exact insertProduction_valid value _ params _ _ _ _ _ _ _ frame table lookup
              source localValid.1 plain (Bool.and_eq_true_iff.mpr json) main
          · intro images equal
            contradiction
        · contradiction
    · contradiction
  · obtain ⟨effect, listed, built⟩ := List.mem_map.mp member
    refine SchemaPlan.finish_valid valid localValid ?_ ?_ built
    · exact materialization_valid localValid.1 applied (List.mem_filter.mp listed).1
    · intro images equal; contradiction
  all_goals contradiction

/-- For any connection, execution context, optional clock, index, statement
and parameters, suppose the context is in execution mode and {name}`Holds`
gives {name}`Database.Valid` for the visible and saved images under the context
profile. If {name}`SchemaConnection.attempts` returns a list successfully,
every successful member has a next connection satisfying the same invariant.
Proof sketch: invert preparation and split on readiness. Apply
{name}`SchemaPlan.covered_valid` to an incomplete listing. Otherwise
validate the effect paired with the selected output for the read frame
and publish the validated local result. -/
theorem SchemaConnection.attempt_valid {c : SchemaConnection} {context : ResolveContext}
    {clock : Option Clock} {index : Nat} {statement : Syntax.Statement} {params : List Value}
    {results : List (Except String SchemaExecution)} (execution : context.mode = .execution)
    (valid : Holds (Database.Valid context.profile) c)
    (ok : c.attempts context clock index statement params = .ok results)
    (result : SchemaExecution) (member : .ok result ∈ results) :
    Holds (Database.Valid context.profile) result.next := by
  unfold attempts at ok
  cases prepared : c.prepare context statement with
  | error reason => simp [prepared, bind, Except.bind] at ok
  | ok plan =>
    simp only [prepared, bind, Except.bind, SchemaPlan.attempts] at ok
    cases focused : c.focus plan.slot with
    | none => rw [focused] at ok; cases ok
    | some target =>
      have localValid := focus_holds valid focused
      have safe := prepare_safe execution prepared focused localValid
      rw [focused] at ok
      cases selected : plan.program c.state.database with
      | error reason => simp [selected] at ok
      | ok s =>
        obtain ⟨applied, link⟩ := SchemaPlan.program_safe safe localValid.1 selected
        simp only [selected] at ok
        split at ok
        case h_2 => cases ok
        rename_i value time
        split at ok
        · cases ok
        split at ok
        · cases ok
        rename_i frame source
        split at ok
        · cases ok
          rcases List.mem_cons.mp member with impossible | covered
          · contradiction
          · exact SchemaPlan.covered_valid _ _ _ _ _ _ valid localValid applied covered
        rename_i ready
        simp at ready
        simp only [SqlState.statementRun, Bool.and_eq_true] at ready
        cases ok
        obtain ⟨run, chosen, built⟩ := List.mem_map.mp member
        have family : ValidImages context.profile (some c.state.database) := by
          intro images same
          cases same
          exact valid.1
        have covered := runStatement_covered localValid.1 family value
          (target.state.counters.view s.counterReads) params s frame link
        have kept := covered.choose ready.1
          (runStatement_valid_withSource value _ params s localValid.1 applied link) _ chosen
        exact SchemaPlan.finish_valid valid localValid kept.1 kept.2 built

/-- In execution mode, suppose the visible and saved images satisfy
{lit}`Database.Valid context.profile` and the step returns a result list
successfully. For every member of that list its next connection also
satisfies {lit}`Holds (Database.Valid context.profile)`.
Proof sketch: use {name}`List.mapM_except_mem` to recover a successful
attempt from the complete projection in {name}`SchemaConnection.step`.
Apply {name}`SchemaConnection.attempt_valid` to that attempt. -/
theorem SchemaConnection.step_valid {c : SchemaConnection} {context : ResolveContext}
    {clock : Option Clock} {index : Nat} {statement : Syntax.Statement} {params : List Value}
    {results : List SchemaExecution} (execution : context.mode = .execution)
    (valid : Holds (Database.Valid context.profile) c)
    (ok : c.step context clock index statement params = .ok results)
    (result : SchemaExecution) (member : result ∈ results) :
    Holds (Database.Valid context.profile) result.next := by
  unfold step at ok
  cases listed : c.attempts context clock index statement params with
  | error => rw [listed] at ok; cases ok
  | ok attempts =>
    simp only [listed, bind, Except.bind] at ok
    obtain ⟨attempt, included, same⟩ := List.mapM_except_mem id _ _ ok result member
    change attempt = .ok result at same
    subst attempt
    exact SchemaConnection.attempt_valid execution valid listed result included

end Belay.Sqlite.Model
