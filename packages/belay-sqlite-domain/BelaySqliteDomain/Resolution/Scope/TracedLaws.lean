module

public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Resolution.Scope.Context
public import BelaySqliteDomain.Resolution.Scope.Traced
public import BelaySqliteDomain.Resolution.Select.FunctionCalls
import BelaySqliteDomain.Resolution.TracedAttr
import all BelaySqliteDomain.Resolution.Scope.Context
import all BelaySqliteDomain.Resolution.Scope.Traced
import all BelaySqliteDomain.Resolution.Select.FunctionCalls

public section

set_option doc.verso true

/-! Dropping the trace gives the result of the corresponding Except operation. -/

namespace Belay.Sqlite.Model

namespace Traced
variable {ε ε' α β : Type}

attribute [traced_drop] Traced.bind Traced.tryCatch

/-- For every step and evidence function, recording the result preserves success and failure.
The projection ignores the visit list by definition. -/
@[traced_drop] theorem drop_retain (fact : α → ResolutionFact) (step : Traced ε α) :
    (retain fact step).drop = step.drop := by rfl

/-- For every step and evidence function, recording the result preserves the
entire name trace. The definition updates only visits. -/
theorem trace_retain (fact : α → ResolutionFact) (step : Traced ε α) :
    (retain fact step).trace = step.trace := by rfl

/-- For every path, log and suffix, collection adds the suffix after the visits.
Proof sketch: induct over the log. At an append, use associativity. -/
theorem collect_suffix (log : VisitLog) (path : List Nat) (tail : List ResolutionVisit) :
    log.collect path tail = log.collect path [] ++ tail := by
  induction log generalizing path tail with
  | empty | one => simp [VisitLog.collect]
  | under _ _ ih => exact ih _ _
  | append left right ih jh =>
    simp only [VisitLog.collect]
    rw [ih path (right.collect path tail), jh path tail, ih path (right.collect path []), List.append_assoc]

/-- On every successful step the last visit records the supplied function
of the actual result. Proof sketch: substitute success into the new field. -/
theorem visits_retain_ok (fact : α → ResolutionFact) (step : Traced ε α) (value : α)
    (ok : step.drop = .ok value) :
    (retain fact step).log.toList = step.log.toList ++ [⟨[], fact value⟩] := by
  simp only [retain, ok, VisitLog.toList, VisitLog.collect, List.reverse_nil]
  exact collect_suffix _ _ _

/-- For every successful recorded step, the last visit is at the root and
contains exactly the evidence for the result. Proof sketch: take the last
entry of the list in {name}`visits_retain_ok`. -/
theorem last_retain (fact : α → ResolutionFact) (step : Traced ε α) (value : α)
    (ok : (retain fact step).drop = .ok value) :
    (retain fact step).log.toList.getLast? = some ⟨[], fact value⟩ := by
  rw [drop_retain] at ok
  simp [visits_retain_ok fact step value ok]

/-- For every value: the projection of a success is the success. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_ok (value : α) : (Traced.ok value : Traced ε α).drop = .ok value := by rfl
/-- For every issue: the projection of a failure is the failure. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_error (issue : ε) : (Traced.error issue : Traced ε α).drop = .error issue := by rfl
/-- For every result: lifting a result into the traced monad does not change it. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_lift (result : Except ε α) : (Traced.lift result).drop = result := by rfl
/-- For every result: lifting an {lit}`Except` result with {lit}`liftM` into the traced monad does not
change it. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_liftM (result : Except ε α) : (liftM result : Traced ε α).drop = result := by rfl
/-- For every occurrence: recording it gives a success with no value. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_record (occurrence : NameOccurrence) :
    (Traced.record occurrence : Traced ε Unit).drop = .ok () := by rfl
/-- For every list of occurrences: recording them gives a success with no value. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_recordAll (occurrences : NameTrace) :
    (Traced.recordAll occurrences : Traced ε Unit).drop = .ok () := by rfl
/-- For every change of issues and computation: the projection of the changed computation is the
changed projection. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_mapError (change : ε → ε') (computation : Traced ε α) :
    (computation.mapError change).drop = computation.drop.mapError change := by rfl
/-- For every change of values and computation: the projection of the changed computation is the
changed projection. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_map (change : α → β) (computation : Traced ε α) :
    (computation.map change).drop = computation.drop.map change := by rfl
/-- For every prefix and computation: moving a computation below a node moves the paths of its
issue and leaves its value. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_under [Underable ε] (prefix_ : List Nat) (computation : Traced ε α) :
    (computation.under prefix_).drop = computation.drop.mapError (Underable.under prefix_) := by rfl
/-- For every prefix and computation: moving only the occurrences below a node leaves the
projection unchanged. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_underTrace (prefix_ : List Nat) (computation : Traced ε α) :
    (computation.underTrace prefix_).drop = computation.drop := by rfl

/-- For every computation and continuation: the projection of a sequence is the sequence of the
projections, so tracing changes no result. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_drop] theorem drop_bind (first : Traced ε α) (next : α → Traced ε β) :
    (first >>= next).drop = first.drop >>= fun value => (next value).drop := by
  show (Traced.bind first next).drop = _
  unfold Traced.bind
  cases first.drop <;> rfl

/-- For every issue: the projection of a thrown issue is the thrown issue. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_throw (issue : ε) : (throw issue : Traced ε α).drop = .error issue := by rfl

/-- For every condition: the projection of a choice is the choice of the projections. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_drop] theorem drop_ite (condition : Prop) [Decidable condition] (yes no : Traced ε α) :
    (if condition then yes else no).drop = if condition then yes.drop else no.drop := by
  split <;> rfl

/-- For every condition: the projection of a dependent choice is the choice of the projections. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_drop] theorem drop_dite (condition : Prop) [Decidable condition] (yes : condition → Traced ε α)
    (no : ¬condition → Traced ε α) :
    (if h : condition then yes h else no h).drop = if h : condition then (yes h).drop else (no h).drop := by
  split <;> rfl

/-- For every value: the projection of {lit}`pure` is {lit}`pure`. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem drop_pure (value : α) : (pure value : Traced ε α).drop = pure value := by rfl

/-- For every value and continuation: a success followed by a continuation is the continuation. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem except_ok_bind (value : α) (next : α → Except ε β) :
    (Except.ok value >>= next) = next value := rfl

/-- For every issue and continuation: a failure followed by a continuation is the failure. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem except_error_bind (issue : ε) (next : α → Except ε β) :
    (Except.error issue >>= next) = Except.error issue := rfl

/-- For every issue: {lit}`throw` in {lit}`Except` is {lit}`Except.error`. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem except_throw (issue : ε) : (throw issue : Except ε α) = Except.error issue := rfl

/-- For every value and change: changing the failure of a success leaves it. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem except_mapError_ok (change : ε → ε') (value : α) :
    Except.mapError change (Except.ok value) = Except.ok value := rfl

/-- For every issue and change: changing the failure of a failure changes the issue. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem except_mapError_error (change : ε → ε') (issue : ε) :
    Except.mapError change (Except.error issue : Except ε α) = Except.error (change issue) := rfl

/-- For every value: {lit}`pure` in {lit}`Except` is {lit}`Except.ok`. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem except_pure (value : α) : (pure value : Except ε α) = Except.ok value := rfl

end Traced

/-! Recording names preserves expression errors and the meaning of conditions. -/

/-- For every path and issue: moving an issue below a node is {name}`ValueIssue.under`. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.underable_valueIssue (path : List Nat) (issue : ValueIssue) :
    Traced.Underable.under path issue = issue.under path := by rfl

/-- For every path: moving an issue below a node is {name}`ValueIssue.under`, as a function. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.underable_valueIssue_function (path : List Nat) :
    (Traced.Underable.under path : ValueIssue → ValueIssue) = ValueIssue.under path := by rfl

/-- For every path and operand computation: the projection of {name}`Traced.condition` is
{name}`condition` of the projection. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_drop] theorem Traced.drop_condition (path : List Nat) (operand : Traced ValueIssue Operand) :
    (Traced.condition path operand).drop = Belay.Sqlite.Model.condition path operand.drop := by
  unfold Traced.condition
  simp only [Traced.drop_map, Traced.drop_under]
  cases operand.drop <;> rfl

/-! Collecting or settling occurrences preserves the values and failures of list traversal. -/

/-- For every computation: keeping its occurrences only on failure does not change the result. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_keepOnFailure (computation : Traced ε α) :
    computation.keepOnFailure.drop = computation.drop := by rfl

/-- For every change and computation: changing the occurrences does not change the result. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_mapOccurrences (change : NameOccurrence → NameOccurrence)
    (computation : Traced ε α) : (computation.mapOccurrences change).drop = computation.drop := by rfl

/-- For every computation: settling its occurrences does not change the result. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_settle (computation : Traced ε α) : computation.settle.drop = computation.drop := by rfl

/-- For every step function and list: the projection of {name}`Traced.mapAll` is the {lit}`mapM` of the
projected step. Proof sketch: induction on the list; push the projection through the monad. -/
@[traced_drop] theorem Traced.drop_mapAll (step : α → Traced ε β) (items : List α) :
    (Traced.mapAll step items).drop = items.mapM fun item => (step item).drop := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [Traced.mapAll, Traced.drop_bind, Traced.drop_pure, ih, List.mapM_cons]

/-- For every step function, start state and list: the projection of {name}`Traced.foldAll` is the
{lit}`foldlM` of the projected step. Proof sketch: induction on the list, generalizing the state; push
the projection through the monad. -/
@[traced_drop] theorem Traced.drop_foldAll (step : β → α → Traced ε β) (start : β) (items : List α) :
    (Traced.foldAll step start items).drop = items.foldlM (fun state item => (step state item).drop) start := by
  induction items generalizing start with
  | nil => rfl
  | cons item rest ih =>
    simp only [Traced.foldAll, Traced.drop_bind, ih, List.foldlM_cons]

/-! Moving a source issue to a child node preserves the original error. -/

/-- For every path and issue: moving a source issue below a node is {name}`SourceIssue.under`. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.underable_sourceIssue (path : List Nat) (issue : SourceIssue) :
    Traced.Underable.under path issue = issue.under path := by rfl

/-- For every path: moving a source issue below a node is {name}`SourceIssue.under`, as a function. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.underable_sourceIssue_function (path : List Nat) :
    (Traced.Underable.under path : SourceIssue → SourceIssue) = SourceIssue.under path := by rfl

/-- The condition of "catalog supported" for a statement on a database and limits: the catalog after the
statement ({name}`Resolved.Statement.applyCatalog`) is valid under the limits. Statements that
leave the catalog unchanged require validity of the input catalog. -/
abbrev Resolved.Statement.AppliedValid (limits : Limits) (statement : Resolved.Statement) (database : Database) : Prop :=
  (statement.applyCatalog database.catalog).Valid limits

/-! Successful resolution preserves the length and order of a list. -/

/-- For a successful {name}`resolveAllFrom`, the result has one value per item, and
for each index with an item, the value at that index is the result of resolving the
item at the start position plus the index. Proof sketch: induction on the items;
the head's value comes first and every later index moves by one. -/
theorem resolveAllFrom_ok (resolveOne : Nat → α → Except ε β) (start : Nat)
    (items : List α) (values : List β) (ok : resolveAllFrom resolveOne start items = .ok values) :
    values.length = items.length ∧ ∀ index item, items[index]? = some item →
      ∃ value, values[index]? = some value ∧ resolveOne (start + index) item = .ok value := by
  induction items generalizing start values with
  | nil => cases ok; simp
  | cons item rest ih =>
    simp only [resolveAllFrom, bind, Except.bind] at ok
    split at ok <;> try contradiction
    rename_i value head
    split at ok <;> try contradiction
    rename_i tail_values tail
    cases ok
    obtain ⟨length, each⟩ := ih (start + 1) tail_values tail
    refine ⟨by simp [length], fun index found h => ?_⟩
    cases index with
    | zero => simp at h; subst h; exact ⟨value, rfl, by simpa using head⟩
    | succ index =>
      obtain ⟨v, hv, hr⟩ := each index found (by simpa using h)
      exact ⟨v, by simpa using hv, by simpa [Nat.add_assoc, Nat.add_comm 1 index] using hr⟩

/-! Resolving a list with a trace stops at the same item as ordinary resolution. -/

/-- For every item function, start and list: the projection of {name}`resolveAllFromTraced` is
{name}`resolveAllFrom` of the projected item function. Proof sketch: induction on the list. -/
@[traced_drop] theorem Traced.drop_resolveAllFromTraced (resolveOne : Nat → α → Traced ε β) (start : Nat)
    (items : List α) :
    (resolveAllFromTraced resolveOne start items).drop = resolveAllFrom (fun position item => (resolveOne position item).drop) start items := by
  induction items generalizing start with
  | nil => rfl
  | cons item rest ih =>
    simp only [resolveAllFromTraced, resolveAllFrom, Traced.drop_bind, Traced.drop_pure, ih]

/-- For every item function and list: the projection of {name}`resolveAllTraced` is
{name}`resolveAll` of the projected item function. Proof sketch: unfold the definitions and push the projection through the monad with {lit}`traced_drop`. -/
@[traced_drop] theorem Traced.drop_resolveAllTraced (resolveOne : Nat → α → Traced ε β) (items : List α) :
    (resolveAllTraced resolveOne items).drop = resolveAll (fun position item => (resolveOne position item).drop) items :=
  Traced.drop_resolveAllFromTraced resolveOne 0 items

/-- The resolution state after the statement: BEGIN saves the catalog unless a catalog is
already saved, COMMIT drops the saved catalog, ROLLBACK restores it, a setting pragma sets the
setting that it carries ({name}`ResolveState.set`), and every other statement applies
{name}`Resolved.Statement.applyCatalog` to the catalog and keeps the saved one. Every statement
keeps the settings, except the setting pragma. -/
def ResolveState.after (state : ResolveState) : Resolved.Statement → ResolveState
  | .begin => { state with saved := state.saved.getD state.catalog }
  | .commit => { state with saved := none }
  | .rollback => { state with catalog := state.saved.getD state.catalog, saved := none }
  | .setting setting on => state.set on setting
  | statement@(.createTable ..) | statement@(.createView ..) | statement@(.createIndex ..) | statement@(.createTrigger ..)
  | statement@(.addColumn ..) | statement@(.rewrite _) | statement@(.dropColumn ..) | statement@(.drop ..)
  | statement@(.insert ..) | statement@(.update ..) | statement@(.upsert ..) | statement@(.insertSelect ..) | statement@(.delete ..)
  | statement@(.prepareError _) | statement@(.query ..) =>
    { state with catalog := statement.applyCatalog state.catalog }

/-- For every state and statement that is not transaction control or a setting
({name}`Resolved.Statement.isControl`), {name}`ResolveState.after` applies the statement's
catalog change and keeps the saved catalog and the settings. Proof sketch: case analysis on the
statement: BEGIN, COMMIT, ROLLBACK and the setting contradict the premise, and every other
constructor is the definition. -/
theorem ResolveState.after_of_isControl (state : ResolveState) {statement : Resolved.Statement}
    (ordinary : statement.isControl = false) :
    state.after statement = { state with catalog := statement.applyCatalog state.catalog } := by
  cases statement with
  | begin | commit | rollback | setting => cases ordinary
  | createTable | createView | createIndex | createTrigger | addColumn | rewrite | dropColumn | drop | insert | update | upsert | insertSelect | delete
  | prepareError | query => rfl

/-- The resolution state is valid under the limits: the current catalog is valid
({name}`Catalog.Valid`), and so is the catalog that an open transaction saved, if there is one. -/
def ResolveState.Valid (limits : Limits) (state : ResolveState) : Prop :=
  state.catalog.Valid limits ∧ ∀ saved, state.saved = some saved → saved.Valid limits

/-! The current and saved catalog properties used by resolver proofs.
{name}`Belay.Sqlite.Model.ResolveState.after` describes transaction and setting changes;
{name}`Belay.Sqlite.Model.ResolveState.Valid` requires both catalogs to be valid. -/

/-- BEGIN keeps the saved catalog if a transaction is active.
Otherwise it saves the current catalog. All other fields stay the same.
Proof sketch: reduce the BEGIN case of the transition. -/
theorem ResolveState.after_begin (state : ResolveState) :
    state.after .begin = { state with saved := state.saved.getD state.catalog } := by rfl

/-- COMMIT clears the saved catalog. Proof sketch: compute the transition. -/
theorem ResolveState.after_commit (state : ResolveState) :
    state.after .commit = { state with saved := none } := by rfl

/-- ROLLBACK restores the saved catalog if present and clears the snapshot.
Proof sketch: compute the transition. -/
theorem ResolveState.after_rollback (state : ResolveState) :
    state.after .rollback = { state with catalog := state.saved.getD state.catalog, saved := none } := by rfl

/-- A setting changes neither the current nor saved catalog.
Proof sketch: inspect each supported setting. -/
theorem ResolveState.after_setting_catalogs (state : ResolveState) (setting : Syntax.PragmaSetting) (on : Bool) :
    (state.after (.setting setting on)).catalog = state.catalog ∧
    (state.after (.setting setting on)).saved = state.saved := by
  cases setting <;> exact ⟨rfl, rfl⟩

/-- Validity covers the current catalog and the saved catalog if present.
Proof sketch: unfold the two requirements. -/
theorem ResolveState.valid_iff (limits : Limits) (state : ResolveState) :
    state.Valid limits ↔ state.catalog.Valid limits ∧ ∀ saved, state.saved = some saved → saved.Valid limits := by rfl

/-- A successful catalog update changes only the catalog field of the resolution state.
Proof sketch: inspect the underlying resolution result and eliminate the error case. -/
theorem ResolveState.withCatalog_ok {state next : ResolveState} {resolved : Resolved.Statement}
    {result : StatementResolution} (ok : state.withCatalog result = .ok (resolved, next)) :
    ∃ catalog, result = .ok (resolved, catalog) ∧ next = { state with catalog } := by
  rcases result with _ | ⟨statement, after⟩
  · cases ok
  · simp only [ResolveState.withCatalog, Except.map, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨_, rfl, rfl⟩

/-- A prepare error leaves the resolution state unchanged.
Proof sketch: compute its catalog transition. -/
theorem ResolveState.after_prepareError (state : ResolveState) (error : PrepareError) :
    state.after (.prepareError error) = state := by rfl

/-- The state after a setting uses the corresponding setting update.
Proof sketch: compute the setting case. -/
theorem ResolveState.after_setting (state : ResolveState) (setting : Syntax.PragmaSetting) (on : Bool) :
    state.after (.setting setting on) = state.set on setting := by rfl

/-- Settings leave both catalogs valid. Proof sketch: each update changes only one flag. -/
theorem ResolveState.Valid.set {state : ResolveState} {limits : Limits} (valid : state.Valid limits)
    (setting : Syntax.PragmaSetting) (on : Bool) : (state.set on setting).Valid limits := by
  cases setting <;> exact valid

/-- Starting a script with a valid catalog gives a valid resolution state.
Proof sketch: the initial state has no saved catalog. -/
theorem ResolveState.valid_initial (profile : Profile) {catalog : Catalog}
    (valid : catalog.Valid profile.limits) : (ResolveState.initial profile catalog).Valid profile.limits := by
  exact ⟨valid, by simp [ResolveState.initial]⟩

/-- Resolution starts with the supplied catalog and no transaction snapshot.
Proof sketch: compute the two fields of the initial state. -/
theorem ResolveState.initial_catalog_saved (profile : Profile) (catalog : Catalog) :
    (ResolveState.initial profile catalog).catalog = catalog ∧
    (ResolveState.initial profile catalog).saved = none := by
  exact ⟨rfl, rfl⟩

/-- A catalog resolver changes only the catalog field on success.
Proof sketch: unfold the result map and its state update. -/
theorem ResolveState.withCatalog_eq (state : ResolveState) (result : StatementResolution) :
    state.withCatalog result = result.map fun (statement, catalog) =>
      (statement, { state with catalog := catalog }) := by rfl

/-- A setting changes only the corresponding connection flag.
Proof sketch: split on the supported flags. -/
theorem ResolveState.set_eq (state : ResolveState) (on : Bool) (setting : Syntax.PragmaSetting) :
    state.set on setting = match setting with
    | .foreignKeys => { state with foreignKeys := on }
    | .recursiveTriggers => { state with recursiveTriggers := on } := by
  cases setting <;> rfl

end Belay.Sqlite.Model
