module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.SchemaStepLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRunPredicateLaws
import Belay.Sqlite.Model.Execution.Claims.ForeignKeyRunLaws
import Belay.Sqlite.Model.Execution.State.StatementExecutionLaws
import Belay.Sqlite.Model.Mutation.Ddl.ResolveStatementFactsLaws
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import Belay.Sqlite.Model.Resolution.Ddl.SchemaLinkLaws
import Belay.Sqlite.Model.Catalog.DropKeyLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.SqlState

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
    split at prepared
    · contradiction
    dsimp only [Except.map] at prepared
    split at prepared
    · contradiction
    next result resolved =>
      obtain ⟨program, after⟩ := result
      cases prepared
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

/-- An output returned by the execution is paired with the local effect
that produced it. Proof sketch: the unsupported output and failed
publication cases cannot return a result. -/
theorem SchemaPlan.finish_published {plan : SchemaPlan} {c : SchemaConnection} {target : Connection}
    {s : Resolved.Statement} {value : Int} {index : Nat} {params : List Value} {frame : Database}
    {run : StatementRun} {result : SchemaExecution}
    (ok : plan.finish c target s value index params frame run = .ok result) :
    c.publish plan (target.afterStep plan.after run.counts (advanceRun index s target.state run)) =
      some result.next := by
  dsimp only [finish, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · contradiction
  all_goals
    split at ok
    · cases ok; assumption
    · contradiction

/-- In execution mode, suppose the visible and saved images satisfy
{lit}`Database.Valid context.profile` and the step returns a result list
successfully. For every member of that list its next connection also
satisfies {lit}`Holds (Database.Valid context.profile)`.
Proof sketch: invert preparation and the execution gates. Find the
effect paired with the selected output and use preservation for an
arbitrary read frame. Publish only the validated local result. -/
theorem SchemaConnection.step_valid {c : SchemaConnection} {context : ResolveContext}
    {clock : Option Clock} {index : Nat} {statement : Syntax.Statement} {params : List Value}
    {results : List SchemaExecution} (execution : context.mode = .execution)
    (valid : Holds (Database.Valid context.profile) c)
    (ok : c.step context clock index statement params = .ok results)
    (result : SchemaExecution) (member : result ∈ results) :
    Holds (Database.Valid context.profile) result.next := by
  unfold step at ok
  cases prepared : c.prepare context statement with
  | error reason => simp [prepared, bind, Except.bind] at ok
  | ok plan =>
    simp only [prepared, bind, Except.bind, SchemaPlan.execute] at ok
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
        rename_i ready
        simp at ready
        simp only [SqlState.statementRun, Bool.and_eq_true] at ready
        obtain ⟨run, chosen, built⟩ := List.mapM_except_mem _ _ _ ok result member
        apply publish_holds valid _ (SchemaPlan.finish_published built)
        apply (Connection.afterStep_holds target plan.after run.counts
          (SqlTransition.counted_holds _ (advanceWith_holds index s localValid _))).1
        apply runStatement_valid_withSource value _ params s localValid.1 applied link
          ready.1
        rcases List.mem_cons.mp chosen with rfl | other
        · exact List.mem_cons_self
        · obtain ⟨alternative, present, rfl⟩ := List.mem_map.mp other
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨alternative, present, rfl⟩)

end Belay.Sqlite.Model
