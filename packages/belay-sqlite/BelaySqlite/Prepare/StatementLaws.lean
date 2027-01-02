module

public import BelaySqlite.Prepare.Statement
public import BelaySqlite.Prepare.BindingLaws
import BelaySqliteDomain
import all BelaySqlite.Prepare.Statement

public section

set_option doc.verso true

/-! Erasure recovers the resolver result and name trace. The reuse laws
tell clients when a prepared handle still matches the current context and state. -/

namespace BelaySqlite
open Belay.Sqlite.Model

/-- For every context, resolution state and statement, erasing preparation gives
the original resolver result and name trace, including the first restriction or
SQLite error, its predicted state where present, and every recorded occurrence.
Proof sketch: project the enhanced run and split on its result. Only the error
constructor can report a SQLite error. -/
theorem prepare_erase (context : ResolveContext) (state : ResolveState) (written : Syntax.Statement) :
    (prepare context state written).erase = resolveStatementTraced context state written := by
  rw [← resolveWithEvidence_erase]
  unfold prepare
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i bound predicted trace visits h
    split
    · rename_i error ok
      rw [h, Resolved.Statement.of_prepareError bound error ok]
      rfl
    · change (Except.ok (ε := NodeRestriction) (bound, predicted), trace) = _
      rw [h]

/-- For every input, the first projection after erasure equals the ordinary
resolver, including all failures. Project the complete trace equality. -/
theorem prepare_result (context : ResolveContext) (state : ResolveState) (written : Syntax.Statement) :
    (prepare context state written).erase.1 = resolveStatement context state written := by
  rw [prepare_erase, resolveStatementTraced_fst]

/-- Every handle has the same statement, predicted state and occurrences as a
fresh traced resolution. Proof sketch: erase its certificate. -/
theorem Prepared.correspondence (p : Prepared) :
    resolveStatementTraced p.context p.input p.written = (.ok (p.bound, p.predicted), p.trace) := by
  rw [← resolveWithEvidence_erase, p.resolved]

/-- Each handle passes the current check exactly when the entire context and
resolution state match. In particular changing a setting, mode or saved catalog
forces a new preparation. Proof sketch: compare the context fields separately. -/
theorem Prepared.current_iff (p : Prepared) (context : ResolveContext) (state : ResolveState) :
    p.current context state = true ↔ p.context = context ∧ p.input = state := by
  cases p with
  | mk ctx =>
    cases ctx
    cases context
    simp [current, and_assoc]

/-- Fresh preparation of the original inputs of any handle returns exactly
that handle. Proof sketch: its certificates fix all data fields, including
the visits and the slot count. Proof fields are irrelevant. -/
theorem Prepared.fresh (p : Prepared) :
    prepare p.context p.input p.written = .ready p := by
  obtain ⟨ctx, input, written, bound, predicted, trace, visits, width, resolved, accepted, shape⟩ := p
  subst width
  unfold prepare
  split
  · rename_i h
    rw [resolved] at h
    cases h
  · rename_i h
    rw [resolved] at h
    cases h
    split
    · rename_i ok
      rw [accepted] at ok
      contradiction
    · rfl

/-- For every handle, context and state, refreshing gives exactly fresh
preparation, including any error or restriction on stale inputs.
Proof sketch: a cache hit fixes both inputs. A miss already uses fresh preparation. -/
theorem Prepared.refresh_eq (p : Prepared) (context : ResolveContext) (state : ResolveState) :
    p.refresh context state = prepare context state p.written := by
  unfold refresh
  split
  · rename_i hit
    obtain ⟨rfl, rfl⟩ := (p.current_iff context state).mp hit
    exact p.fresh.symm
  · rfl

/-- For any execution request, profile, state, runtime continuation and hint,
the hint has no effect on the result. This includes errors, restrictions,
rebound values, successor states and permitted observations when the continuation
returns them. Proof sketch: rewrite the cached case to the fresh case before
checking the current bindings or calling the continuation. -/
theorem Request.check_eq_fresh {α : Type} (request : Request) (profile : Profile)
    (state : ResolveState) (runtime : Prepared → List Value → α)
    (hint : Option { p : Prepared // p.written = request.written }) :
    request.check profile state runtime hint = request.check profile state runtime none := by
  cases hint with
  | none => rfl
  | some p => simp [check, Prepared.refresh_eq, p.property]

/-- For every execution request that prepares successfully, a binding failure
prevents dispatch, even with a hint. Proof sketch: discard the hint and
simplify the fresh check with the two results. -/
theorem Request.reject_binding {α : Type} (request : Request) (profile : Profile)
    (state : ResolveState) (runtime : Prepared → List Value → α)
    (hint : Option { p : Prepared // p.written = request.written }) (p : Prepared)
    (ok : prepare ⟨profile, .execution⟩ state request.written = .ready p) (error : BindingError)
    (bad : checkBindings p.context.profile (parameterWidth p.written) request.values = .error error) :
    request.check profile state runtime hint = .error (.binding p error) := by
  rw [check_eq_fresh]
  simp [check, ok, Preparation.use, p.shape, bad]

/-- Every successfully prepared request with valid bindings passes the original
ordered values to the current runtime continuation. No earlier answer or support
decision can override that result. Proof sketch: discard the hint, substitute
the fresh handle and use the exact binding acceptance law. -/
theorem Request.dispatch {α : Type} (request : Request) (profile : Profile)
    (state : ResolveState) (runtime : Prepared → List Value → α)
    (hint : Option { p : Prepared // p.written = request.written }) (p : Prepared)
    (ok : prepare ⟨profile, .execution⟩ state request.written = .ready p)
    (width : Nat) (slots : parameterWidth p.written = some width)
    (within : width ≤ p.context.profile.limits.variableNumber)
    (fits : request.values.length ≤ width)
    (supported : ∀ v ∈ request.values, bindingSupported p.context.profile.limits v = true) :
    request.check profile state runtime hint = .ok (runtime p request.values) := by
  have good := (checkBindings_ok_iff p.context.profile p.width request.values request.values).mpr
    ⟨rfl, ⟨width, p.shape.trans slots, within, fits⟩, supported⟩
  rw [check_eq_fresh]
  simp [check, ok, Preparation.use, good]

/-- For every successful check, the result is the supplied continuation
on a prepared handle and these exact values. Proof sketch: remove the hint
and inspect fresh preparation and binding. Only acceptance returns a value. -/
theorem Request.checked {α : Type} (request : Request) (profile : Profile)
    (state : ResolveState) (runtime : Prepared → List Value → α)
    (hint : Option { p : Prepared // p.written = request.written }) {a : α}
    (ok : request.check profile state runtime hint = .ok a) :
    ∃ p, a = runtime p request.values := by
  rw [check_eq_fresh] at ok
  simp only [check, Preparation.use] at ok
  split at ok <;> try contradiction
  split at ok
  · contradiction
  · rename_i bound h
    obtain ⟨rfl, _⟩ := (checkBindings_ok_iff ..).mp h
    exact ⟨_, (Except.ok.inj ok).symm⟩

end BelaySqlite
