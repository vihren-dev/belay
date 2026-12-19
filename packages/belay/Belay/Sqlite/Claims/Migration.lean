import Belay.Sqlite.Claims.ViewMonad

set_option doc.verso true

/-! Migration claims describe when schema changes translate or preserve application behavior.
They compare queries and the effects of running an application before or after a migration. -/

namespace Belay.Sqlite.Migration

/-- The supplied predicate holds and the migration succeeds at this original context
on its actual and every raw/concrete branch. Earlier trace errors impose no extra
condition. A moved application can make the later migration fail without removing
this original context from the domain. Keep migration success as a separate claim. -/
def Domain {μ : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (state : ExecutionContext) : Prop :=
  pre state ∧ migration.SucceedsFrom state.clock state.index state.connection

/-- The domain of a migration is decidable when its predicate is and the migration is a finite
program: the decision runs the model, so a closed claim about the domain is certified by evaluation.
The decision of success is classical at an output {name}`Model.Output.permitted`
({name}`Sql.decidableSucceedsFrom`), so the instance is not compiled. -/
noncomputable instance Domain.decidable {μ : Type} (migration : Sql μ)
    (pre : ExecutionContext → Prop)
    [DecidablePred pre] (state : ExecutionContext) : Decidable (Domain migration pre state) :=
  inferInstanceAs (Decidable (pre state ∧ migration.SucceedsFrom state.clock state.index state.connection))

/-- Run the migration, then the application, returning the application's value.
An unmodeled migration stop still returns none through the ordinary interpreter. -/
def after {μ α : Type} (migration : Sql μ) (application : Sql α) : Sql α :=
  migration.bind fun _ => application

/-- Observe the application after a quiet migration segment. The annotation keeps
all migration failures and the ordinary execution's returned application value. -/
def afterView {μ α : Type} (migration : Sql μ) (application : Sql α) : Sql.View (after migration application) :=
  (Sql.View.quiet migration).bind (fun _ => application) fun _ => Sql.View.identity application

/-- Run the application, then the migration, retaining the application's value
when both return. A migration stop gives no value, as in ordinary bind execution. -/
def before {μ α : Type} (application : Sql α) (migration : Sql μ) : Sql α :=
  application.bind fun value => migration.bind fun _ => .pure value

/-- Observe the application before a quiet migration, with a separate annotation
for every returned application value and every migration continuation. -/
def beforeView {μ α : Type} (application : Sql α) (migration : Sql μ) : Sql.View (before application migration) :=
  (Sql.View.identity application).bind _ fun value =>
    (Sql.View.quiet migration).bind (fun _ => .pure value) fun _ => .pure value

/-- At this original context, if the explicit predicate holds and the migration
succeeds, the original application and its replacement after the migration have
equal projected actual values/traces and branch observations. Final state is omitted.
If the original migration fails or the predicate is false, this proposition is vacuous.
This flexible primitive accepts arbitrary programs; query helpers add read-only admission. -/
def TranslatesAt {μ α : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (original replacement : Sql α) (state : ExecutionContext) : Prop :=
  Domain migration pre state →
    (Sql.View.identity original).ObservationEquivAt (afterView migration replacement) state

/-- Translation at every context in the original migration-success domain of the
supplied predicate. It compares query observations when the caller supplies queries;
the primitive also permits other programs without claiming state equivalence. -/
def TranslatesOn {μ α : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (original replacement : Sql α) : Prop := ∀ state, TranslatesAt migration pre original replacement state

/-- At this context the migration preserves the application's weak observations
on its original success domain: translation uses the same program on both sides.
Outside that domain it requires nothing. -/
def PreservesAt {μ α : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (application : Sql α) (state : ExecutionContext) : Prop := TranslatesAt migration pre application application state

/-- Preservation at every context satisfying the supplied predicate and original
migration success. The relation retains application values and errors, but not final state. -/
def PreservesOn {μ α : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (application : Sql α) : Prop := TranslatesOn migration pre application application

/-- On the original migration-success domain at this context, application-then-migration
and migration-then-replacement have equal projected full actual and branch observations.
Both orders return the application's value, and retain full connection, clock and raw
index. A failure introduced by moving the application remains observable and cannot
remove the original context from the domain. Success of that later migration is
not a domain premise. Outside the domain this is vacuous. -/
def CommutesAsAt {μ α : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (application replacement : Sql α) (state : ExecutionContext) : Prop :=
  Domain migration pre state → (beforeView application migration).EquivAt (afterView migration replacement) state

/-- Full contextual commutation with a replacement at every context satisfying the
explicit predicate and original migration success. No fresh-context reset is applied. -/
def CommutesAsOn {μ α : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (application replacement : Sql α) : Prop := ∀ state, CommutesAsAt migration pre application replacement state

/-- At this context, full commutation uses the same application in both orders,
on the explicit original migration-success domain. Outside it the claim is vacuous. -/
def CommutesAt {μ α : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (application : Sql α) (state : ExecutionContext) : Prop := CommutesAsAt migration pre application application state

/-- Full commutation with the same application at every context in the explicit
original migration-success domain. It retains counter and clock effects. -/
def CommutesOn {μ α : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (application : Sql α) : Prop := CommutesAsOn migration pre application application

/-- Query translation on every valid bundled database satisfying the predicate and
every complete fresh environment, whenever the migration succeeds at that original
context. Both scripts must be single read-only statements. Application output lists
are also their returned values; only the migration's trace segment is quiet.
Failure of the original migration makes that instance vacuous. Use {name}`TranslatesAt`
for arbitrary supplied contexts, programs or a different returned application value. -/
def QueryTranslates {μ : Type} (migration : Sql μ) (original replacement : Script)
    (pre : Database → Prop) (_original : original.isQuery = true := by check_query)
    (_replacement : replacement.isQuery = true := by check_query) : Prop :=
  ∀ db, pre db → ∀ env : Env, env.Complete →
    TranslatesAt migration (fun _ => True) (send original) (send replacement) (ExecutionContext.initial db env)

/-- Preserve this single read-only query on every admitted database and complete
fresh environment where the original migration succeeds. It is the same-query case
of {name}`QueryTranslates`, with the same explicit vacuity outside the success domain. -/
def QueryPreserves {μ : Type} (migration : Sql μ) (query : Script) (pre : Database → Prop)
    (readOnly : query.isQuery = true := by check_query) : Prop :=
  QueryTranslates migration query query pre readOnly readOnly

/-- Full commutation with a replacement on every valid bundled database satisfying
the predicate and every complete fresh environment where the original migration
succeeds. Application return types are arbitrary; both execution orders retain that
value. The supplied-context primitive is {name}`CommutesAsAt`. -/
def CommutesAs {μ α : Type} (migration : Sql μ) (application replacement : Sql α)
    (pre : Database → Prop) : Prop :=
  ∀ db, pre db → ∀ env : Env, env.Complete →
    CommutesAsAt migration (fun _ => True) application replacement (ExecutionContext.initial db env)

/-- Full fresh-context commutation with the same application, for every valid database
in the predicate and complete environment where the migration originally succeeds.
Use {name}`CommutesOn` when intermediate contexts must also be covered. -/
def Commutes {μ α : Type} (migration : Sql μ) (application : Sql α) (pre : Database → Prop) : Prop :=
  CommutesAs migration application application pre

/-- A pure migration preserves every application at every supplied context and
predicate. It adds no step and returns immediately. Proof sketch: its continuation
and view reduce to the unchanged application's identity view. -/
theorem preserves_pure {μ α : Type} (value : μ) (application : Sql α) (pre : ExecutionContext → Prop) :
    PreservesOn (.pure value) pre application := by
  intro state _
  exact rfl

/-- A pure migration preserves every admitted read-only query in all valid databases
and complete fresh environments. Proof sketch: specialize pure preservation at each
initial context; no state or environment assumption is discarded. -/
theorem queryPreserves_pure {μ : Type} (value : μ) (query : Script) (pre : Database → Prop)
    (readOnly : query.isQuery = true) : QueryPreserves (.pure value) query pre readOnly := by
  intro db _ env _
  exact preserves_pure value (send query) (fun _ => True) (ExecutionContext.initial db env)

/-- A translation over a context predicate also holds over a stronger predicate,
with the same migration-success domain. Proof sketch: strengthen only the supplied
predicate; reuse success at the identical original context. -/
theorem TranslatesOn.restrict {μ α : Type} {migration : Sql μ} {original replacement : Sql α}
    {pre narrower : ExecutionContext → Prop} (same : TranslatesOn migration pre original replacement)
    (implies : ∀ state, narrower state → pre state) : TranslatesOn migration narrower original replacement := by
  intro state entry
  exact same state ⟨implies state entry.1, entry.2⟩

/-- Full commutation over a context predicate also holds over a stronger predicate,
without adding success of the moved migration. Proof sketch: strengthen only the
explicit precondition at the original context. -/
theorem CommutesAsOn.restrict {μ α : Type} {migration : Sql μ} {application replacement : Sql α}
    {pre narrower : ExecutionContext → Prop} (same : CommutesAsOn migration pre application replacement)
    (implies : ∀ state, narrower state → pre state) : CommutesAsOn migration narrower application replacement := by
  intro state entry
  exact same state ⟨implies state entry.1, entry.2⟩

/-- If the migration does not succeed at the original context, translation on its
success domain imposes no comparison there. Proof sketch: the domain includes the
contradicted success assumption. This is vacuity, not a success theorem. -/
theorem translatesAt_of_failure {μ α : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (original replacement : Sql α) (state : ExecutionContext)
    (failure : ¬ migration.SucceedsFrom state.clock state.index state.connection) :
    TranslatesAt migration pre original replacement state := fun entry => False.elim (failure entry.2)

/-- Original migration failure also makes the full commutation instance vacuous.
Failure only after moving the application does not satisfy this premise.
Proof sketch: the domain's original success contradicts the given failure. -/
theorem commutesAsAt_of_failure {μ α : Type} (migration : Sql μ) (pre : ExecutionContext → Prop)
    (application replacement : Sql α) (state : ExecutionContext)
    (failure : ¬ migration.SucceedsFrom state.clock state.index state.connection) :
    CommutesAsAt migration pre application replacement state := fun entry => False.elim (failure entry.2)

end Belay.Sqlite.Migration

namespace Belay.Sqlite

open Lean Elab Term

/-- Mark all successful outputs of this exact script or program as hidden in a
view. Errors, stops and returned values remain. For example, {lean}`quiet (Sql.pure ())`
is a descriptor, not an action in a {name}`Sql` do block. Use {name}`Sql.View.bind`
to mark a segment explicitly, or {name}`Sql.View.identity` to retain all outputs. -/
def quiet {σ α : Type} [Runnable σ α] (program : σ) : Sql.View (Runnable.toSql program) :=
  Sql.View.quiet (Runnable.toSql program)

/-- Fresh query preservation, with an optional schema and an optional SQL guard. Without
{lit}`on`, the claim covers every database. With {lit}`on shop`, it covers every database with
the catalog of the database {lit}`shop` ({name}`Database.HasCatalog`), for example
{lit}`addEmailLower preserves namedCustomers on shop`. The guard uses the default
{name}`Holds`. Read-only query admission is checked when the term elaborates. Use the form
without {lit}`on` when the claim must hold whatever the schema is. -/
syntax:20 (name := migrationPreserves) term:21 " preserves " term:21 (" on " term:21)? (" where " term:21)? : term

/-- Fresh query translation, retaining both queries' return values and observations.
The optional SQL guard uses default {name}`Holds`; both queries must be read-only. -/
syntax:20 (name := migrationTranslates) term:21 " translates " term:21 " to " term:21
  (" where " term:21)? : term

/-- Fresh full-context commutation, optionally with a replacement application and a
default-{name}`Holds` SQL guard. Both applications return the same Lean type. -/
syntax:20 (name := migrationCommutes) term:21 " commutes " "with " term:21
  (" as " term:21)? (" where " term:21)? : term

/-- Elaborate the named patterns to their public fresh-context primitives. Each
quantifies over all admitted bundled databases and complete environments, then tests
migration success at the original context. Query guards retain the default observation;
use the explicit context predicates in {name}`Migration.TranslatesOn` or
{name}`Migration.CommutesAsOn` for other restrictions. -/
@[term_elab migrationPreserves, term_elab migrationTranslates, term_elab migrationCommutes]
def elabMigrationPattern : TermElab := fun term expectedType => do
  let expanded ← match term with
    | `($migration preserves $query on $schema where $guard) =>
      let admitted ← withRef query `(by check_query)
      let guarded ← withRef guard `(by check_query)
      `(Migration.QueryPreserves (Runnable.toSql $migration) $query
        (fun db => Database.HasCatalog db $schema ∧ Holds $guard db $guarded) $admitted)
    | `($migration preserves $query on $schema) =>
      let admitted ← withRef query `(by check_query)
      `(Migration.QueryPreserves (Runnable.toSql $migration) $query (fun db => Database.HasCatalog db $schema) $admitted)
    | `($migration preserves $query where $guard) =>
      let admitted ← withRef query `(by check_query)
      let guarded ← withRef guard `(by check_query)
      `(Migration.QueryPreserves (Runnable.toSql $migration) $query (fun db => Holds $guard db $guarded) $admitted)
    | `($migration preserves $query) =>
      let admitted ← withRef query `(by check_query)
      `(Migration.QueryPreserves (Runnable.toSql $migration) $query (fun _ => True) $admitted)
    | `($migration translates $query to $replacement where $guard) =>
      let original ← withRef query `(by check_query)
      let changed ← withRef replacement `(by check_query)
      let guarded ← withRef guard `(by check_query)
      `(Migration.QueryTranslates (Runnable.toSql $migration) $query $replacement
        (fun db => Holds $guard db $guarded) $original $changed)
    | `($migration translates $query to $replacement) =>
      let original ← withRef query `(by check_query)
      let changed ← withRef replacement `(by check_query)
      `(Migration.QueryTranslates (Runnable.toSql $migration) $query $replacement (fun _ => True) $original $changed)
    | `($application commutes with $migration as $replacement where $guard) =>
      let guarded ← withRef guard `(by check_query)
      `(Migration.CommutesAs (Runnable.toSql $migration) (Runnable.toSql $application)
        (Runnable.toSql $replacement) (fun db => Holds $guard db $guarded))
    | `($application commutes with $migration as $replacement) =>
      `(Migration.CommutesAs (Runnable.toSql $migration) (Runnable.toSql $application)
        (Runnable.toSql $replacement) (fun _ => True))
    | `($application commutes with $migration where $guard) =>
      let guarded ← withRef guard `(by check_query)
      `(Migration.Commutes (Runnable.toSql $migration) (Runnable.toSql $application) (fun db => Holds $guard db $guarded))
    | `($application commutes with $migration) =>
      `(Migration.Commutes (Runnable.toSql $migration) (Runnable.toSql $application) (fun _ => True))
    | _ => throwUnsupportedSyntax
  elabTerm expanded expectedType

end Belay.Sqlite
